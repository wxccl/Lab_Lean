"""Independent checks for the bounded, source-level square-pulse profile."""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import Any

from lab.contract import POLICY, PROFILE, monitored_source, project_digest
from lab.ingest.files import MAX_DOCUMENT_BYTES, MAX_SOURCES, MAX_TEXT_BYTES, MAX_TOTAL_BYTES, reject_redirection
from lab.render_lean import render_model

from .lean import prove
from .report import write_report as write_reports

DEPENDENCIES = {
    "SOURCE-001": (),
    "TIME-001": ("SOURCE-001",),
    "CTRL-002": ("TIME-001",),
    "LEAN-001": ("CTRL-002",),
    "EMP-001": (),
}
REQUIRED = tuple(key for key in DEPENDENCIES if key != "EMP-001")


def _finding(id: str, status: str, message: str, *, kind: str, locations=(),
             expected=None, actual=None, witness=None, blocked_by=(), fix="") -> dict:
    return {
        "id": id, "status": status, "message": message,
        "evidence_kind": kind, "locations": list(locations),
        "expected": expected, "actual": actual, "witness": witness,
        "blocked_by": list(blocked_by), "fix": fix, "impact": [],
        "recheck": f"lab check <project> --explain {id}",
    }


def _chain(id: str) -> set[str]:
    return {a for dep in DEPENDENCIES[id] for a in {dep} | _chain(dep)}


def _aggregate(findings: list[dict], sources: list[dict], technical: str, only: str | None):
    scope = "PARTIAL" if only else "FULL"
    chosen = {only} | _chain(only) if only in DEPENDENCIES else set(DEPENDENCIES)
    selected = [item for item in findings if item["id"] in chosen or technical != "OK"]
    required = [key for key in REQUIRED if key in chosen]
    results = [item["status"] for item in selected if item["id"] in required]
    if technical != "OK":
        overall, code = technical, 3
    elif "FAIL" in results:
        overall, code = "FAIL", 1
    elif not results or any(status != "PASS" for status in results):
        overall, code = "UNKNOWN", 2
    else:
        overall, code = "PASS", 0
    roots = [
        item["id"] for item in selected
        if item["id"] != "EMP-001" and item["status"] != "PASS" and not item["blocked_by"]
    ]
    ranking = {"ERROR": 0, "INVALID": 0, "FAIL": 1}
    roots.sort(key=lambda key: ranking.get(next(r["status"] for r in selected if r["id"] == key), 2))
    for item in selected:
        todo = [item["id"]]
        reach = set()
        while todo:
            parent = todo.pop()
            for child in selected:
                if parent in child["blocked_by"] and child["id"] not in reach:
                    reach.add(child["id"])
                    todo.append(child["id"])
        item["impact"] = sorted(reach)
    return {
        "schema_version": 1, "profile": PROFILE, "policy": POLICY,
        "technical": technical, "overall": overall, "exit_code": code,
        "checked_scope": scope, "required": required, "findings": selected,
        "sources": sources, "root_causes": roots,
    }


def _invalid(sources: list[dict], message: str, only: str | None):
    row = _finding("SOURCE-001", "INVALID", message, kind="SOURCE",
                   expected="与锁一致的来源和规格", fix="从原始来源重建工程并核对锁")
    return _aggregate([row], sources, "INVALID", only)


def _verify_snapshots(directory: Path, sources: list[dict]) -> list[dict]:
    stale = []
    total = 0
    for source in sources:
        src = monitored_source(directory, source["path"])
        try:
            cursor = directory
            for segment in src.relative_to(directory).parts:
                cursor /= segment
                reject_redirection(cursor)
            if not src.is_file():
                raise ValueError("来源必须是普通文件")
            limit = min(MAX_DOCUMENT_BYTES if src.suffix.lower() == ".pdf" else MAX_TEXT_BYTES,
                        MAX_TOTAL_BYTES - total)
            if src.stat().st_size > limit:
                raise ValueError("来源文件超出本配置的检验上限")
            with src.open("rb") as handle:
                data = handle.read(limit + 1)
            if len(data) > limit:
                raise ValueError("来源文件超出本配置的检验上限")
            total += len(data)
            if sha256(data).hexdigest() != source["sha256"]:
                stale.append({"source_id": source["id"]})
        except FileNotFoundError:
            stale.append({"source_id": source["id"]})
    return stale


def _blocked(id: str, blocker: str, kind: str) -> dict:
    return _finding(id, "UNKNOWN", "上游必需证据尚未建立", kind=kind,
                    blocked_by=(blocker,), actual="BLOCKED",
                    fix=f"先复核 {blocker}")


def _time(pulse: dict | None, warning_location: dict | None = None) -> dict:
    if pulse is None:
        return _finding("TIME-001", "UNKNOWN", "缺少可静态确定的门控边沿", kind="WORKFLOW",
                        locations=(warning_location,) if warning_location is not None else (),
                        expected="同一时基、同一通道的一对边沿和正持续时间",
                        fix="补齐受支持的简单时序路径")
    start, end = pulse["start"], pulse["end"]
    locations = (pulse["off_location"], pulse["on_location"])
    details = {"start": start, "end": end, "width": end - start, "unit": "tick",
               "channel": pulse["channel"]}
    if start < 0 or end <= start:
        return _finding("TIME-001", "FAIL", "请求边沿违反时基或正持续时间", kind="WORKFLOW",
                        locations=locations, expected="0 ≤ start < end", actual=details,
                        witness=details, fix="沿源码核对开启和关闭时刻")
    return _finding("TIME-001", "PASS", "同一通道和时基的请求边沿有正时长", kind="WORKFLOW",
                    locations=locations, expected="0 ≤ start < end", actual=details)


def _angle(facts: dict, timing: dict) -> tuple[dict, tuple[int, int, int, int | None] | None]:
    id = "CTRL-002"
    if timing["status"] != "PASS":
        return _blocked(id, "TIME-001", "BOUND"), None
    goal, cal, pulse = (facts[key] for key in ("goal", "calibration", "pulse"))
    locations = [pulse["off_location"], pulse["on_location"]]
    if goal:
        locations.append(goal["location"])
        if goal["model_location"] != goal["location"]:
            locations.append(goal["model_location"])
    if cal:
        locations.append(cal["location"])
    if goal is None or cal is None:
        missing = "目标与 π 时间标定" if goal is None and cal is None else (
            "独立理论目标" if goal is None else "π 时间标定")
        return _finding(id, "UNKNOWN", f"缺少{missing}", kind="BOUND", locations=locations,
                        expected="独立目标与该模型适用的正标定域", fix=f"补入{missing}的来源"), None

    lo, hi = cal["lo"], cal["hi"]
    if not (0 < lo <= hi):
        return _finding(id, "INVALID", "π 时间标定的论域为空或包含非正时间",
                        kind="BOUND", locations=[cal["location"]], expected="0 < lo ≤ hi",
                        actual={"lo": lo, "hi": hi, "unit": "tick"},
                        fix="按独立标定记录重建正的 π 时间区间"), None
    w = pulse["end"] - pulse["start"]
    nominal = Fraction(goal["nominal"])
    tolerance = Fraction(goal["tolerance"])
    if tolerance < 0:
        return _finding(id, "INVALID", "目标容差低于零", kind="SOURCE", locations=[goal["location"]],
                        expected="0 ≤ tolerance", actual=str(tolerance), fix="重新核对目标定义"), None
    lower, upper = nominal - tolerance, nominal + tolerance
    actual = [Fraction(w, hi), Fraction(w, lo)]
    measured = {"model_theta_over_pi_min": str(actual[0]), "model_theta_over_pi_max": str(actual[1]),
                "request_width_ticks": w, "pi_time_ticks": [lo, hi]}
    expected = {"quantity": "theta_over_pi", "quantifier": "forall", "lo": str(lower), "hi": str(upper)}
    if lower <= actual[0] <= actual[1] <= upper:
        return _finding(id, "PASS", "请求脉宽在整个标定域内满足给定模型目标", kind="BOUND",
                        locations=locations, expected=expected, actual=measured), (w, lo, hi, None)

    # Prefer the integer midpoint when it is already sufficient. The extrema
    # give a reproducible witness when only the boundary is outside tolerance.
    p = next(p for p in ((lo + hi) // 2, lo, hi) if not lower <= Fraction(w, p) <= upper)
    witness = {"p": p, "w": w, "theta_over_pi": str(Fraction(w, p)),
               "required_lo": str(lower), "required_hi": str(upper), "unit": "tick"}
    return _finding(id, "FAIL", "请求脉宽无法保证旋转目标，域内存在超差实例", kind="BOUND",
                    locations=locations, expected=expected, actual=measured, witness=witness,
                    fix="检查关闭沿、时基和对应标定，保留原目标以复查"), (w, lo, hi, p)


def _lean(angle: dict, proof_input: tuple | None, facts: dict) -> dict:
    if proof_input is None:
        return _blocked("LEAN-001", "CTRL-002", "LEAN")
    goal = facts["goal"]
    nominal, tolerance = Fraction(goal["nominal"]), Fraction(goal["tolerance"])
    lower, upper = nominal - tolerance, nominal + tolerance
    model = render_model(facts)
    if (nominal, tolerance) == (Fraction(3, 10), Fraction(1, 200)):
        audit = prove(*proof_input, model=model)
    else:
        audit = prove(*proof_input, model=model,
                      bounds=(lower.numerator, lower.denominator, upper.numerator, upper.denominator))
    if audit.status == "FAIL":
        return _finding("LEAN-001", "UNKNOWN", audit.message, kind="LEAN",
                        locations=angle["locations"], actual={**audit.metadata, "proof_status": "FAIL"},
                        fix="检查声明、类型和依赖公理")
    finding = _finding("LEAN-001", audit.status, audit.message, kind="LEAN",
                    locations=angle["locations"], actual=audit.metadata,
                    expected="内核接受当前整数区间命题或反例，且公理审计通过",
                    witness=(audit.metadata if audit.status == "FAIL" else None),
                    fix="核对工具链版本和受信模板诊断" if audit.status != "PASS" else "")
    if audit.source is not None:
        finding["proof_source"] = audit.source
    return finding


def evaluate(project_dir: Path, project: dict[str, Any], lock: dict[str, Any], *, only: str | None = None) -> dict:
    from lab.formalize import extract

    sources = project["sources"]
    warning_locations = {}
    if only is not None and only not in DEPENDENCIES:
        return _invalid(sources, "未知的核验义务 ID", only)
    try:
        if not 1 <= len(sources) <= MAX_SOURCES or len({s["id"] for s in sources}) != len(sources):
            raise ValueError("来源为空、超出数量上限或有重复 ID")
        if project["profile"] != PROFILE or lock["profile"] != PROFILE or lock["policy"] != POLICY:
            raise ValueError("策略或配置不受支持")
        if (lock["sources"] != {s["id"]: s["sha256"] for s in sources} or
                lock["project_sha256"] != project_digest(project)):
            raise ValueError("工程内容与锁不一致")
        stale = _verify_snapshots(project_dir, sources)
        if not stale:
            try:
                facts = extract(project_dir, sources, warning_locations=warning_locations)
            except (ValueError, OSError):
                stale = _verify_snapshots(project_dir, sources)
                if not stale:
                    raise
            else:
                stale = _verify_snapshots(project_dir, sources)
        if not stale:
            # Older v1 locks predate the separate model citation. Use the
            # reconstructed citation in reports, preserving the locked bytes.
            expected = facts
            if facts["goal"] and project["goal"] and "model_location" not in project["goal"]:
                expected = dict(facts, goal=facts["goal"].copy())
                del expected["goal"]["model_location"]
            if any(project[key] != expected[key] for key in ("goal", "calibration", "pulse", "gaps")):
                raise ValueError("工程规格与从来源重建的事实不一致")
    except (ValueError, OSError, KeyError) as exc:
        return _invalid(sources, str(exc), only)

    if stale:
        source = _finding("SOURCE-001", "UNKNOWN", "STALE · 原件缺失或摘要已变更",
                          kind="SOURCE", locations=stale, expected="与锁一致的输入摘要",
                          fix="用正确原件重建项目，之前证据不再生效")
        timing = _blocked("TIME-001", "SOURCE-001", "WORKFLOW")
        angle = _blocked("CTRL-002", "TIME-001", "BOUND")
        lean = _blocked("LEAN-001", "CTRL-002", "LEAN")
        return _finish(source, timing, angle, lean, sources, only)
    return evaluate_facts(facts, sources, only=only, diagnostics=warning_locations)


def evaluate_facts(facts, sources, *, only=None, diagnostics=None):
    """Check facts just rebuilt from a single source-bound instance."""
    warning_locations = diagnostics or {}
    source = _finding("SOURCE-001", "PASS", "来源摘要和重新提取的事实一致", kind="SOURCE",
                      actual=warning_locations.get("paper"),
                      locations=[{"source_id": src["id"]} for src in sources])
    selection = ({only} | _chain(only)) if only else set(DEPENDENCIES)
    timing = (_time(facts["pulse"], warning_locations.get("GAP-SEQ"))
              if "TIME-001" in selection else None)
    if timing and timing["status"] == "UNKNOWN":
        for gap in facts.get("gaps", []):
            if gap["reason"] in {"SEQUENCE_LIMIT", "LEGACY_PRINT_SYNTAX"}:
                message = gap["message"]
                if gap["reason"] == "SEQUENCE_LIMIT":
                    message += "位置指向模块首条语句。"
                timing.update(message=message, actual=gap["reason"],
                              fix="附上经复核的单通道静态请求及原脚本对应位置")
                break
    if timing and "call" in warning_locations:
        detail = warning_locations["call"]
        timing.update(status=detail["status"], actual=detail)
    angle, proof_input = _angle(facts, timing) if "CTRL-002" in selection else (None, None)
    lean = _lean(angle, proof_input, facts) if "LEAN-001" in selection else None
    if angle is not None and angle["status"] == "UNKNOWN" and facts.get("gaps"):
        angle["actual"] = {"gaps": facts["gaps"]}
        for gap in facts["gaps"]:
            for key in ("location", "locations"):
                locations = gap.get(key) or []
                angle["locations"].extend([locations] if isinstance(locations, dict) else locations)
        blocked_calibrations = warning_locations.get("GAP-CAL", [])
        angle["locations"].extend(
            {key: row[key] for key in ("source_id", "line", "page", "column") if key in row}
            for row in blocked_calibrations if "source_id" in row)
    return _finish(source, timing, angle, lean, sources, only)


def _finish(source, timing, angle, lean, sources, only):
    empirical = _finding("EMP-001", "NOT_RUN", "本配置覆盖离线源级核验，未检验真实采集",
                         kind="EMPIRICAL", expected="与 shot 配对的真实测量与仪器记录")
    findings = [row for row in (source, timing, angle, lean, empirical) if row is not None]
    technical = "ERROR" if lean and lean["status"] == "ERROR" else "OK"
    if angle and angle["status"] == "INVALID":
        technical = "INVALID"
    return _aggregate(findings, sources, technical, only)
