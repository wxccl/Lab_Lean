"""Recognize a restricted experiment methods block with page or line provenance."""

from __future__ import annotations

from fractions import Fraction
from io import BytesIO
import re
import unicodedata

from .files import IntakeError, Source

NUMBER = r"[0-9]{1,8}(?:\.[0-9]{1,12})?"
TARGET = re.compile(rf"Target angle / pi\s*=\s*({NUMBER})\s*\+/-\s*({NUMBER})", re.IGNORECASE)
MODEL = re.compile(r"Model:\s*resonant square pulse with (?:a )?fixed axis", re.IGNORECASE)
CALIBRATION = re.compile(r"Pi time:\s*\[\s*([0-9]{1,10})\s*,\s*([0-9]{1,10})\s*\]\s*tick", re.IGNORECASE)
MAX_PDF_PAGES = 64
MAX_EXTRACTED_CHARS = 512_000

def _locations(source: Source):
    if not source.name.lower().endswith(".pdf"):
        yield from ((line, {"line": i}) for i, line in enumerate(source.as_text().splitlines(), 1))
        return
    try:
        from pypdf import PdfReader
    except ImportError as exc:
        raise IntakeError("PDF intake requires the pinned pypdf dependency") from exc
    try:
        reader = PdfReader(BytesIO(source.data), strict=True)
        if reader.is_encrypted:
            raise IntakeError("encrypted PDF intake is unsupported")
        if len(reader.pages) > MAX_PDF_PAGES:
            raise IntakeError(f"PDF exceeds {MAX_PDF_PAGES} pages")
        characters = 0
        for i, page in enumerate(reader.pages, 1):
            content = page.extract_text() or ""
            characters += len(content)
            if characters > MAX_EXTRACTED_CHARS:
                raise IntakeError("PDF extracted text exceeds limit")
            yield from ((line, {"page": i}) for line in content.splitlines())
    except IntakeError:
        raise
    except Exception as exc:
        raise IntakeError(f"{source.name} is not a readable selectable-text PDF") from exc

def _normalize(value: str, *, tex: bool) -> str:
    value = unicodedata.normalize("NFKC", value)
    if tex:
        value = value.split("%", 1)[0].strip().replace(r"\pi", "pi").replace(r"\pm", "+/-")
        value = value.replace("$", "").removesuffix(r"\\").strip()
        value = re.sub(r"\\(?:textbf|emph)\{([^{}]*)\}", r"\1", value)
    value = value.replace("π", "pi").replace("±", "+/-").strip()
    return re.sub(r"\s*/\s*pi\b", " / pi", value, flags=re.IGNORECASE).rstrip(".")

def _declaration(line: str):
    if match := TARGET.fullmatch(line):
        return "goal", tuple(str(Fraction(value)) for value in match.groups())
    if match := CALIBRATION.fullmatch(line):
        return "calibration", tuple(map(int, match.groups()))
    if line.casefold().startswith("model:"):
        return "model", bool(MODEL.fullmatch(line))
    return None


def _read_paper(source: Source, source_id: str, binding: dict | None) -> dict:
    blocks: list[list[tuple]] = []
    current = []
    last_page = None
    any_text = False
    totals, symmetry, order, hold = [], [], [], []
    for original, location in _locations(source):
        line = _normalize(original, tex=source.name.lower().endswith(".tex"))
        page = location.get("page")
        declaration = _declaration(line)
        if (declaration is None or page != last_page) and current:
            blocks.append(current)
            current = []
        last_page = page
        if not line:
            continue
        any_text = True
        origin = {"source_id": source_id, **location}
        if declaration is not None:
            current.append((*declaration, origin))
        elif match := re.fullmatch(r"Total side population:\s*([0-9]{1,10})", line, re.I):
            totals.append({"total": int(match[1]), "location": origin})
        elif line.casefold() == "side populations: equal":
            symmetry.append(origin)
        elif match := re.fullmatch(r"Sequence:\s*([\w-]+(?:\s*->\s*[\w-]+)+)", line, re.I):
            order.append({"steps": re.split(r"\s*->\s*", match[1]), "location": origin})
        elif match := re.fullmatch(r"Hold time:\s*([0-9]{1,10}) tick", line, re.I):
            hold.append({"ticks": int(match[1]), "location": origin})
    if current:
        blocks.append(current)

    goal = calibration = None
    goal_reason = "UNRECOGNIZED_GOAL"
    cal_reason = "UNRECOGNIZED_CALIBRATION"
    indexed = {kind: [(index, value, location) for index, block in enumerate(blocks)
                      for role, value, location in block if role == kind]
               for kind in ("model", "goal", "calibration")}
    if binding is None:
        models, targets, calibrations = (indexed[k] for k in ("model", "goal", "calibration"))
    else:
        def requested(role):
            line = binding.get(role + "_line")
            if type(line) is not int or line <= 0:
                return []
            return [row for row in indexed[role] if row[2].get("line") == line]

        models, targets, calibrations = (requested(k) for k in ("model", "goal", "calibration"))

    if len(targets) > 1 or (targets and len(models) > 1):
        goal_reason = "AMBIGUOUS_GOAL"
    elif len(targets) == len(models) == 1 and models[0][1]:
        block, (nominal, tolerance), origin = targets[0]
        model_block, _, model_location = models[0]
        if block != model_block:
            goal_reason = "MODEL_OUTSIDE_BLOCK"
        elif any(sum(role == key for role, _, _ in blocks[block]) != 1 for key in ("model", "goal")):
            goal_reason = "AMBIGUOUS_GOAL"
        else:
            goal = {"quantity": "theta_over_pi", "nominal": nominal, "tolerance": tolerance,
                    "model": "resonant_square_fixed_axis", "location": origin,
                    "model_location": model_location}
    if len(calibrations) > 1:
        cal_reason = "AMBIGUOUS_CALIBRATION"
    elif calibrations:
        cal_block, (lo, hi), origin = calibrations[0]
        if goal is None or cal_block != block:
            cal_reason = "CALIBRATION_OUTSIDE_BLOCK"
        elif sum(role == "calibration" for role, _, _ in blocks[cal_block]) != 1:
            cal_reason = "AMBIGUOUS_CALIBRATION"
        else:
            calibration = {"lo": lo, "hi": hi, "unit": "tick", "location": origin}
    if not any_text and source.name.lower().endswith(".pdf"):
        goal_reason = cal_reason = "NO_SELECTABLE_TEXT"
    observations = {}
    if totals:
        observations["populations"] = totals
        if symmetry and len(totals) == 1:
            observations["conditional_mean_per_side"] = {
                "value": str(Fraction(totals[0]["total"], 2)), "assumption": symmetry[0]}
    if order:
        observations["order"] = order
        observations["hold_times"] = hold
        observations["missing"] = ([] if calibration else ["pi_time"]) + ([] if hold else ["hold_time"])
    return {"goal": goal, "calibration": calibration, "observations": observations,
            "goal_reason": goal_reason, "calibration_reason": cal_reason,
            "candidates": {kind: [{"block": block + 1, **location} for block, _, location in rows[:12]]
                           for kind, rows in indexed.items()}}


def read_paper(source: Source, source_id: str) -> dict:
    """Read a unique compact methods block without interpreting prose."""
    return _read_paper(source, source_id, None)


def read_bound_paper(source: Source, source_id: str, binding: dict) -> dict:
    """Select exact whole text lines in one block, with no PDF line guessing."""
    return _read_paper(source, source_id, binding)
