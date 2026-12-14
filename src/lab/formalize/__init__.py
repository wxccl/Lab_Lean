"""Construct the first Lab_Lean project profile from bounded local evidence."""

from __future__ import annotations

import json
from pathlib import Path, PurePosixPath

from lab.ingest.files import IntakeError, Source, collect, read_source, reject_redirection
from lab.ingest.paper import read_bound_paper, read_paper
from lab.ingest.sequence import call_diagnostic, parse_sequence

PROFILE = "rabi-square-v1"
ROLES = {"paper": "goal", "sequence": "sequence"}

def _fields(inputs: list[tuple[dict, Source]], *,
            warning_locations: dict[str, dict] | None = None,
            binding: dict | None = None) -> dict:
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
        data = (read_paper(source, record["id"]) if binding is None
                else read_bound_paper(source, record["id"], binding))
        if warning_locations is not None and data["observations"]:
            warning_locations["paper"] = data["observations"]
        goal, calibration = data["goal"], data["calibration"]

        def candidate_note(role):
            found = data["candidates"][role]
            if not found:
                return ""
            spans = ", ".join(f"{source.name[:120]}:{item['line']}" if "line" in item
                              else f"{source.name[:120]} 第 {item['page']} 页"
                              for item in found[:6])
            return f" 未绑定候选 {spans}。"

        if goal is None:
            add_gap("GAP-GOAL", data["goal_reason"],
                    f"{source.name}。需要同一声明块内唯一的目标和模型。" + candidate_note("goal"))
        if calibration is None:
            add_gap("GAP-CAL", data["calibration_reason"],
                    f"{source.name}。需要归属于本实验、以 tick 为单位的 π 脉冲时长区间。"
                    + candidate_note("calibration"))
            if warning_locations is not None and data["candidates"]["calibration"]:
                warning_locations["GAP-CAL"] = data["candidates"]["calibration"]

    if sequence is None:
        add_gap("GAP-SEQ", "MISSING_SEQUENCE", "补充单通道且无条件分支的数字门控时序。")
    elif isinstance(sequence, str):
        add_gap("GAP-SEQ", "AMBIGUOUS_SOURCE", "存在多个时序来源。请用 --entry 指定文件。候选 " + sequence)
    else:
        record, source = sequence
        pulse, reason, message, line = parse_sequence(source, record["id"])
        if pulse is not None and binding is not None and pulse["channel"] != binding.get("channel"):
            line = pulse["on_location"]["line"]
            reason = "CHANNEL_BINDING_MISMATCH"
            message = f"{source.name}:{line}。时序通道 {pulse['channel']} 不符合独立绑定。"
            pulse = None
        if pulse is None:
            add_gap("GAP-SEQ", reason, message)
            if warning_locations is not None and line is not None:
                warning_locations["GAP-SEQ"] = {"source_id": record["id"], "line": line}
                if reason == "UNSUPPORTED_SEQUENCE":
                    if detail := call_diagnostic(source, line):
                        warning_locations["call"] = detail
    return {"goal": goal, "calibration": calibration, "pulse": pulse, "gaps": gaps}


def bound_fields(paper: Source, sequence: Source, binding: dict, paper_id: str = "S001",
                 sequence_id: str = "S002") -> dict:
    """Resolve one declared block and one complete static script."""
    return _fields([({"id": paper_id, "role": "goal"}, paper),
                    ({"id": sequence_id, "role": "sequence"}, sequence)], binding=binding)


def generate(
    input_path: Path, output: Path, *, entry: str | None = None, profile: str | None = None,
) -> dict:
    """Snapshot the selected sources; write their manifest and return project fields."""
    input_path, output = Path(input_path), Path(output)
    if profile not in (None, PROFILE):
        raise IntakeError(f"unsupported profile: {profile}")
    sources = collect(input_path)
    excluded = []
    if entry is not None:
        requested = entry.replace("\\", "/").removeprefix("./")
        selected = next((source for source in sources if source.name == requested), None)
        if selected is None:
            raise IntakeError("--entry must identify a supported path relative to the input")
        excluded = [source.name for source in sources if source.role == selected.role and source != selected]
        sources = [source for source in sources if source.role != selected.role or source == selected]

    inputs = []
    for index, source in enumerate(sources, 1):
        record = {"id": f"S{index:03d}", "path": f"source/{source.name}",
                  "role": ROLES[source.role], "sha256": source.sha256}
        inputs.append((record, source))
    notes = {}
    fields = _fields(inputs, warning_locations=notes)
    if "paper" in notes:
        output.mkdir(parents=True, exist_ok=True)
        with (output / "observations.json").open("x", encoding="utf-8") as stream:
            json.dump(notes["paper"], stream, ensure_ascii=False, indent=2)
    records = [record for record, _ in inputs]
    # The CLI owns project-level atomic publication. Refuse existing source copies.
    source_root = output / "source"
    source_root.mkdir(parents=True, exist_ok=False)
    if entry is not None:
        with (output / "selection.json").open("x", encoding="utf-8") as stream:
            json.dump({"selected": [source.name for source in sources], "excluded": excluded},
                      stream, ensure_ascii=False, indent=2)
            stream.write("\n")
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
