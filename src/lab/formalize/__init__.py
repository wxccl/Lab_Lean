"""Construct the first Lab_Lean project profile from bounded local evidence."""

from __future__ import annotations

import json
from pathlib import Path, PurePosixPath

from lab.ingest.files import IntakeError, Source, collect, read_source, reject_redirection
from lab.ingest.paper import read_paper
from lab.ingest.sequence import parse_sequence

PROFILE = "rabi-square-v1"
ROLES = {"paper": "goal", "sequence": "sequence"}

def _fields(inputs: list[tuple[dict, Source]], *,
            warning_locations: dict[str, dict] | None = None) -> dict:
    by_role = {role: [] for role in ROLES.values()}
    for record, source in inputs:
        by_role[record["role"]].append((record, source))
    goal = calibration = pulse = None
    gaps = []

    def add_gap(identifier: str, reason: str, message: str) -> None:
        gaps.append({"id": identifier, "reason": reason, "message": message})

    def role_input(role: str):
        choices = by_role[role]
        if len(choices) == 1:
            return choices[0]
        if not choices:
            return None
        labels = ", ".join(f"{record['id']} {source.name[:150]}" for record, source in choices[:6])
        if len(choices) > 6:
            labels += f"。其余 {len(choices) - 6} 项见 source/manifest.json"
        return labels

    paper = role_input("goal")
    sequence = role_input("sequence")
    if paper is None:
        add_gap("GAP-GOAL", "MISSING_GOAL", "补充独立的实验目标、模型和容差。")
        add_gap("GAP-CAL", "MISSING_CALIBRATION", "补充以 tick 为单位的 π 脉冲时长区间。")
    elif isinstance(paper, str):
        for identifier in ("GAP-GOAL", "GAP-CAL"):
            add_gap(identifier, "AMBIGUOUS_SOURCE", "存在多个目标来源。请用 --entry 指定文件。候选 " + paper)
    else:
        record, source = paper
        data = read_paper(source, record["id"])
        goal, calibration = data["goal"], data["calibration"]
        if goal is None:
            add_gap("GAP-GOAL", data["goal_reason"], f"{source.name}. 需要一组明确、经独立复核的目标和模型。")
        if calibration is None:
            add_gap("GAP-CAL", data["calibration_reason"], f"{source.name}. 需要一组以 tick 为单位的 π 脉冲时长区间。")

    if sequence is None:
        add_gap("GAP-SEQ", "MISSING_SEQUENCE", "补充单通道且无条件分支的数字门控时序。")
    elif isinstance(sequence, str):
        add_gap("GAP-SEQ", "AMBIGUOUS_SOURCE", "存在多个时序来源。请用 --entry 指定文件。候选 " + sequence)
    else:
        record, source = sequence
        pulse, reason, message, line = parse_sequence(source, record["id"])
        if pulse is None:
            add_gap("GAP-SEQ", reason, message)
            if warning_locations is not None and line is not None:
                warning_locations["GAP-SEQ"] = {"source_id": record["id"], "line": line}
    return {"goal": goal, "calibration": calibration, "pulse": pulse, "gaps": gaps}

def generate(
    input_path: Path, output: Path, *, entry: str | None = None, profile: str | None = None,
) -> dict:
    """Snapshot the selected sources; write their manifest and return project fields."""
    input_path, output = Path(input_path), Path(output)
    if profile not in (None, PROFILE):
        raise IntakeError(f"unsupported profile: {profile}")
    sources = collect(input_path)
    if entry is not None:
        requested = entry.replace("\\", "/").removeprefix("./")
        selected = next((source for source in sources if source.name == requested), None)
        if selected is None:
            raise IntakeError("--entry must identify a supported path relative to the input")
        sources = [source for source in sources if source.role != selected.role or source == selected]

    inputs = []
    for index, source in enumerate(sources, 1):
        record = {"id": f"S{index:03d}", "path": f"source/{source.name}",
                  "role": ROLES[source.role], "sha256": source.sha256}
        inputs.append((record, source))
    fields = _fields(inputs)
    records = [record for record, _ in inputs]
    # The CLI owns project-level atomic publication. Refuse existing source copies.
    source_root = output / "source"
    source_root.mkdir(parents=True, exist_ok=False)
    for record, source in inputs:
        destination = output.joinpath(*PurePosixPath(record["path"]).parts)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(source.data)
    with (source_root / "manifest.json").open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(records, stream, ensure_ascii=False, sort_keys=True, indent=2)
        stream.write("\n")
    return {"schema_version": 1, "profile": PROFILE, "sources": records, **fields}

def extract(project_dir: Path, sources: list[dict], *,
            warning_locations: dict[str, dict] | None = None) -> dict:
    """Re-read frozen sources, optionally with diagnostics outside the project schema."""
    project_dir = Path(project_dir)
    reject_redirection(project_dir)
    source_root = project_dir / "source"
    reject_redirection(source_root)
    inputs = []
    for record in sources:
        name = record["path"]
        relative = PurePosixPath(name)
        if (relative.parts[:1] != ("source",) or len(relative.parts) < 2
                or relative.as_posix() != name or ".." in relative.parts
                or any(":" in component or "\\" in component for component in relative.parts)):
            raise IntakeError("source path must be a canonical path under source/")
        destination = source_root
        for part in relative.parts[1:]:
            destination /= part
            reject_redirection(destination)
        source = read_source(destination, source_root)
        if ROLES[source.role] != record["role"] or source.sha256 != record["sha256"]:
            raise IntakeError(f"source role or SHA-256 changed: {name}")
        inputs.append((record, source))
    return _fields(inputs, warning_locations=warning_locations)
