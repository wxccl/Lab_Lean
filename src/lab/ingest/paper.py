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

def read_paper(source: Source, source_id: str) -> dict:
    targets: list[tuple] = []
    calibrations: list[tuple] = []
    model_location = None
    other_models = False
    any_text = False
    for original, location in _locations(source):
        line = _normalize(original, tex=source.name.lower().endswith(".tex"))
        if not line:
            continue
        any_text = True
        origin = {"source_id": source_id, **location}
        if match := TARGET.fullmatch(line):
            nominal, tolerance = (str(Fraction(value)) for value in match.groups())
            targets.append((nominal, tolerance, origin))
        elif match := CALIBRATION.fullmatch(line):
            lo, hi = map(int, match.groups())
            calibrations.append((lo, hi, origin))
        elif line.casefold().startswith("model:"):
            if MODEL.fullmatch(line):
                if model_location is None:
                    model_location = origin
            else:
                other_models = True

    goal = None
    calibration = None
    goal_reason = "UNRECOGNIZED_GOAL"
    cal_reason = "UNRECOGNIZED_CALIBRATION"
    if targets and (len({row[:2] for row in targets}) > 1 or (model_location and other_models)):
        goal_reason = "AMBIGUOUS_GOAL"
    elif targets and model_location and not other_models:
        nominal, tolerance, origin = targets[0]
        goal = {"quantity": "theta_over_pi", "nominal": nominal, "tolerance": tolerance,
                "model": "resonant_square_fixed_axis", "location": origin,
                "model_location": model_location}
    if calibrations:
        if len({row[:2] for row in calibrations}) > 1:
            cal_reason = "AMBIGUOUS_CALIBRATION"
        else:
            lo, hi, origin = calibrations[0]
            calibration = {"lo": lo, "hi": hi, "unit": "tick", "location": origin}
    if not any_text and source.name.lower().endswith(".pdf"):
        goal_reason = cal_reason = "NO_SELECTABLE_TEXT"
    return {"goal": goal, "calibration": calibration,
            "goal_reason": goal_reason, "calibration_reason": cal_reason}
