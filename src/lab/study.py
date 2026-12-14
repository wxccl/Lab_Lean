"""Compose a bounded set of existing checks under a caller-approved manifest."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
from tempfile import TemporaryDirectory

from .contract import MAX_JSON, decode_json, project_digest, read_json, valid_digest, write_json
from .ingest.files import MAX_DOCUMENT_BYTES, MAX_SOURCES, reject_redirection

PROFILE = "study-v1"
MAX_RUNS = 32
MAX_HDF = 256 * 1024 * 1024
_IDENT = re.compile(r"[A-Za-z0-9_-]{1,64}")
_CLOCK = re.compile(r"[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*")
_SHA = re.compile(r"[a-f0-9]{64}")

# These are minimum obligations even when the manifest's require list omits one.
_LAYOUTS = {
    "rabi-square-v1": ({"paper", "sequence"}, set(), ("SOURCE-001", "TIME-001", "CTRL-002", "LEAN-001")),
    "suite-shot-v1": ({"script", "shot", "suite_profile", "globals"}, {"connection"},
                      ("SUITE-GLOBALS", "SUITE-PAIR", "SUITE-REQUEST", "SUITE-COMPARE", "SUITE-TARGET")),
    "batch-v1": ({"case"}, {"suite_profile"}, ("BATCH-001", "RESOURCE-001")),
    "science-v1": ({"case"}, {"paper"}, ()),
}


def _object(value, fields, label, *, optional=()):
    if not isinstance(value, dict) or not fields <= value.keys() or value.keys() - fields - set(optional):
        raise ValueError(f"{label} 字段不符合 study-v1")


def _identifier(value):
    return isinstance(value, str) and _IDENT.fullmatch(value) is not None


def _source_parts(name):
    if not isinstance(name, str) or not name or len(name) > 240:
        raise ValueError("来源需要规范的相对路径")
    parts = PurePosixPath(name).parts
    if (not parts or len(parts) > 4 or "/".join(parts) != name
            or any(part in {".", "..", "/"} or part[-1:] in {".", " "}
                   or any(ord(c) < 32 or c in '\\:*?"<>|' for c in part)
                   or re.fullmatch(r"(?i:CON|PRN|AUX|NUL|COM[0-9¹²³]|LPT[0-9¹²³])", part.split(".")[0])
                   for part in parts)):
        raise ValueError("来源路径越界或不具备跨平台语义")
    return parts


def _actual_file(root, parts):
    cursor = root
    reject_redirection(cursor)
    for name in parts:
        cursor /= name
        reject_redirection(cursor)
    if not cursor.is_file():
        raise ValueError(f"{cursor.name} 需要普通文件")
    return cursor


def _load_manifest(path):
    reject_redirection(path)
    if not path.is_file():
        raise ValueError("研究清单需要普通文件")
    with path.open("rb") as stream:
        raw = stream.read(MAX_JSON + 1)
    return raw, decode_json(raw, path.name)


def _runs(study):
    for experiment in study["experiments"]:
        for run in experiment["runs"]:
            yield experiment["id"], run


def _validate(study):
    _object(study, {"schema_version", "profile", "id", "coverage", "sources", "experiments"}, "清单")
    if (type(study["schema_version"]) is not int or study["schema_version"] != 1
            or study["profile"] != PROFILE or study["coverage"] != "declared" or not _identifier(study["id"])):
        raise ValueError("清单版本、profile、范围或 ID 无效")
    sources, experiments = study["sources"], study["experiments"]
    if not isinstance(sources, dict) or not 1 <= len(sources) <= MAX_SOURCES:
        raise ValueError("来源数量超出范围")
    paths = set()
    for sid, source in sources.items():
        _object(source, {"path", "sha256"}, f"source {sid}")
        path = "/".join(_source_parts(source["path"])).casefold()
        if not _identifier(sid) or not valid_digest(source["sha256"]) or path in paths:
            raise ValueError(f"来源 ID、摘要或路径无效或重复 {sid}")
        if any(path.startswith(prior + "/") or prior.startswith(path + "/") for prior in paths):
            raise ValueError("来源路径不能同时用作文件与目录")
        paths.add(path)
    if not isinstance(experiments, list) or not 1 <= len(experiments) <= MAX_RUNS:
        raise ValueError("实验数量超出范围")
    experiment_ids, count = set(), 0
    for experiment in experiments:
        _object(experiment, {"id", "runs"}, "实验", optional={"links"})
        eid, runs = experiment["id"], experiment["runs"]
        if not _identifier(eid) or eid in experiment_ids or not isinstance(runs, list) or not runs:
            raise ValueError("实验 ID 无效、重复或没有实例")
        experiment_ids.add(eid)
        count += len(runs)
        if count > MAX_RUNS:
            raise ValueError("实例数量超出范围")
        run_ids = set()
        for run in runs:
            _object(run, {"id", "kind", "inputs", "require"}, "实例", optional={"binding", "target"})
            rid, kind, inputs, required = (run[k] for k in ("id", "kind", "inputs", "require"))
            if not _identifier(rid) or rid in run_ids or not _identifier(kind):
                raise ValueError("实例 ID 或 kind 无效或重复")
            run_ids.add(rid)
            if (not isinstance(required, list) or not 1 <= len(required) <= 64
                    or not all(_identifier(item) for item in required) or len(set(required)) != len(required)):
                raise ValueError(f"{eid}.{rid} 必检项为空、重复或无效")
            if (not isinstance(inputs, dict) or not inputs or not all(_identifier(k) for k in inputs)
                    or not all(_identifier(sid) and sid in sources for sid in inputs.values())):
                raise ValueError(f"{eid}.{rid} 存在未声明来源或角色")
            if kind not in _LAYOUTS:
                continue
            fields, optional, _ = _LAYOUTS[kind]
            _object(inputs, fields, f"{eid}.{rid}.inputs", optional=optional)
            if kind == "rabi-square-v1":
                _validate_rabi(run)
            elif kind == "suite-shot-v1":
                from .suite.verify import validate_independent_target

                if "binding" in run:
                    raise ValueError("Suite 版连接关系由 suite_profile 提供")
                validate_independent_target(run.get("target"))
            elif "target" in run or "binding" in run:
                raise ValueError("批次和科学实例的命题由已固定的原生 JSON 提供")
        _validate_links(experiment)


def _validate_links(experiment):
    links = experiment.get("links", [])
    if not isinstance(links, list) or len(links) > MAX_RUNS:
        raise ValueError("实验关联表无效")
    kinds = {run["id"]: run["kind"] for run in experiment["runs"]}
    seen = set()
    for link in links:
        _object(link, {"angle", "shot", "tick_ns"}, "角度与编译时序关联")
        for key, kind in (("angle", "rabi-square-v1"), ("shot", "suite-shot-v1")):
            rid = link[key]
            if not _identifier(rid) or kinds.get(rid) != kind or rid in seen:
                raise ValueError("关联必须在同一实验内唯一配对角度与编译时序实例")
            seen.add(rid)
        if type(link["tick_ns"]) is not int or not 0 < link["tick_ns"] <= 10**15:
            raise ValueError("关联必须声明正整数 tick_ns")


def _ratio(value):
    if not isinstance(value, str) or not re.fullmatch(r"-?[0-9]{1,20}(/[1-9][0-9]{0,19})?", value):
        raise ValueError("角度目标需用整数字符串或精确分数")
    from fractions import Fraction

    return Fraction(value)


def _validate_rabi(run):
    binding, target = run.get("binding"), run.get("target")
    _object(binding, {"model_line", "goal_line", "calibration_line", "channel", "clock"}, "方脉冲绑定")
    for key in ("model_line", "goal_line", "calibration_line"):
        line = binding[key]
        if key == "calibration_line" and line is None:
            continue
        if type(line) is not int or not 1 <= line <= 512 * 1024:
            raise ValueError("声明位置需为正整数行号")
    clock = binding["clock"]
    if (not _identifier(binding["channel"]) or not isinstance(clock, str)
            or len(clock) > 200 or not _CLOCK.fullmatch(clock)):
        raise ValueError("绑定必须声明通道和时钟")
    _object(target, {"quantity", "nominal", "tolerance", "quantifier"}, "方脉冲目标")
    if target["quantity"] != "theta_over_pi" or target["quantifier"] != "forall":
        raise ValueError("方脉冲目标只支持全域角度比")
    _ratio(target["nominal"])
    if _ratio(target["tolerance"]) < 0:
        raise ValueError("目标容差不能为负")


def _limit(path):
    suffix = path.suffix.lower()
    if suffix in {".h5", ".hdf", ".hdf5"}:
        return MAX_HDF
    if suffix == ".pdf":
        return MAX_DOCUMENT_BYTES
    return MAX_JSON


def _read_file(path, output=None):
    """Read or copy the same bytes we hash, with an aggregate budget per study."""
    size, digest = 0, sha256()
    limit = _limit(path)
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            size += len(chunk)
            if size > limit:
                raise ValueError(f"{path.name} 超出读取上限")
            digest.update(chunk)
            if output is not None:
                output.write(chunk)
    return size, digest.hexdigest()


def _sources(study, root, destination=None):
    usable, issues = {}, {}
    total = 0
    for sid, record in study["sources"].items():
        parts = _source_parts(record["path"])
        try:
            path = _actual_file(root, parts)
        except FileNotFoundError:
            issues[sid] = "MISSING_SOURCE"
            continue
        if path.stat().st_size > min(_limit(path), MAX_HDF - total):
            raise ValueError(f"{path.name} 超出研究快照的读取上限")
        if destination is None:
            size, digest = _read_file(path)
        else:
            copied = destination.joinpath(*parts)
            copied.parent.mkdir(parents=True, exist_ok=True)
            with copied.open("xb") as handle:
                size, digest = _read_file(path, handle)
            path = copied
        total += size
        if total > MAX_HDF:
            raise ValueError("研究快照总大小超出读取上限")
        if digest == record["sha256"]:
            usable[sid] = path
        else:
            issues[sid] = "STALE_SOURCE"
    return usable, issues


def _projection(run, available):
    """Derive the reviewable view from the current immutable inputs."""
    facts = model = None
    if run["kind"] == "rabi-square-v1" and set(run["inputs"].values()) <= available.keys():
        from .formalize import bound_fields
        from .ingest.files import read_source
        from .render_lean import render_model

        paper_id, seq_id = (run["inputs"][role] for role in ("paper", "sequence"))
        paper, sequence = available[paper_id], available[seq_id]
        paper_source, sequence_source = (read_source(p, p.parent) for p in (paper, sequence))
        if paper_source.role != "paper" or sequence_source.role != "sequence":
            raise ValueError("声明与时序来源的文件类型不匹配")
        facts = bound_fields(paper_source, sequence_source, run["binding"], paper_id, seq_id)
        model = render_model(facts)
    if run["kind"] == "science-v1" and run["inputs"]["case"] in available:
        from .science.quensen import KIND, describe

        case = read_json(available[run["inputs"]["case"]])
        if isinstance(case, dict) and case.get("kind") == KIND:
            if set(run["inputs"]) != {"case", "paper"} or run["inputs"]["case"] == run["inputs"]["paper"]:
                raise ValueError("quensen03302-v1 研究必须分别绑定 case 和论文 PDF")
            if (case.get("profile") != "science-v1" or type(case.get("schema_version")) is not int
                    or case["schema_version"] != 1 or set(case) - {"schema_version", "profile", "kind", "spec", "label"}
                    or "label" in case and not isinstance(case["label"], str)):
                raise ValueError("quensen03302-v1 案例字段无效")
            facts = describe(case.get("spec"))
            paper_id = run["inputs"]["paper"]
            if paper_id in available and available[paper_id].suffix.lower() != ".pdf":
                raise ValueError("quensen03302-v1 论文角色必须引用 PDF")
        elif "paper" in run["inputs"]:
            raise ValueError("论文 PDF 角色仅适用于 quensen03302-v1")
    return {"run": run, "facts": facts, "model": model}


def generate_study(path, staging):
    raw, study = _load_manifest(path)
    _validate(study)
    snapshots = staging / "source"
    snapshots.mkdir()
    available, issues = _sources(study, path.parent, snapshots)
    cases = staging / "cases"
    cases.mkdir()
    for i, (_, run) in enumerate(_runs(study), 1):
        write_json(cases / f"{i:04d}.json", _projection(run, available))
    (staging / "study.json").write_bytes(raw)
    return len(study["sources"]), len(issues)


def acceptance(required=(), *, missing=(), excluded=(), reasons=(),
               expected=None, actual=None, eligible=False, declared=False):
    return {"eligible": eligible, "scope": "declared" if declared else "local",
            "expected_sha256": expected, "actual_sha256": actual,
            "required": list(required), "missing": list(missing), "excluded": list(excluded),
            "reasons": list(reasons)}


def local_acceptance(report, excluded=()):
    required = report.get("required", ())
    statuses = {row["id"]: row["status"] for row in report["findings"]}
    missing = [claim for claim in required if statuses.get(claim) != "PASS"]
    reasons = ["SCOPE_NOT_CONFIRMED"]
    if excluded or report["checked_scope"] == "PARTIAL":
        reasons.append("PARTIAL_CHECK")
    if report.get("profile") == "suite-shot-v1" and "SUITE-TARGET" not in statuses:
        reasons.append("TARGET_NOT_CHECKED")
    if report.get("profile") == "rabi-square-v1" and "TIME-001" in statuses:
        missing.extend(claim for claim in _LAYOUTS["rabi-square-v1"][2] if claim not in statuses)
    return acceptance(required, missing=missing, excluded=excluded, reasons=reasons)


def _diagnostic(item, status, message, locations=(), *, actual=None):
    technical = status if status in {"ERROR", "INVALID"} else "OK"
    return {"overall": technical if technical != "OK" else "UNKNOWN", "technical": technical,
            "required": [], "findings": [{"id": item, "status": status, "message": message,
                                         "locations": list(locations), "actual": actual}]}


def _evaluate(run, view, available):
    kind = run["kind"]
    paths = {key: available[sid] for key, sid in run["inputs"].items()}
    if kind == "rabi-square-v1":
        from .check import evaluate_facts

        facts, target, binding = (view["facts"], run["target"], run["binding"])
        goal, calibration, pulse = (facts[k] for k in ("goal", "calibration", "pulse"))
        named_locations = []
        if goal:
            named_locations.extend([("goal_line", goal["location"]),
                                    ("model_line", goal["model_location"])])
        if calibration:
            named_locations.append(("calibration_line", calibration["location"]))
        wrong = [location for key, location in named_locations
                 if (location.get("source_id") != run["inputs"]["paper"]
                     or location.get("line") != binding[key])]
        if pulse and (pulse["channel"] != binding["channel"] or any(
                pulse[key].get("source_id") != run["inputs"]["sequence"]
                for key in ("on_location", "off_location"))):
            wrong.append(pulse["on_location"])
        if wrong:
            return _diagnostic("SOURCE-001", "INVALID", "重建命题的来源或通道不符合独立绑定", wrong)
        if goal and any(_ratio(goal[k]) != _ratio(target[k]) for k in ("nominal", "tolerance")):
            return _diagnostic("SOURCE-001", "INVALID", "独立目标与所选原文目标不符", [goal["location"]])
        return evaluate_facts(facts, [])
    if kind == "suite-shot-v1":
        from .suite.verify import evaluate_suite

        return evaluate_suite(paths["script"], shot_path=paths["shot"], profile_path=paths["suite_profile"],
                              globals_path=paths["globals"], connection_path=paths.get("connection"),
                              independent_target=run["target"])
    if kind not in _LAYOUTS:
        return _diagnostic("SCOPE-001", "UNSUPPORTED", f"研究清单尚无 {kind} 实例适配")
    data = read_json(paths["case"])
    if not isinstance(data, dict) or data.get("profile") != kind:
        raise ValueError("实例 kind 与原生输入 profile 不一致")
    if kind == "batch-v1":
        from .workflow.verify import evaluate_workflow

        if data.get("shot_inputs"):
            return _diagnostic("SCOPE-001", "UNSUPPORTED", "内含 shot 文件引用的批次请走原生入口")
        return evaluate_workflow(paths["case"], paths.get("suite_profile"))
    from .science.verify import evaluate_science

    if data.get("kind") == "gps-wigner":
        return _diagnostic("SCOPE-001", "UNSUPPORTED", "内含证据文件引用的 GPS 请走原生科学入口")
    if "paper" in paths:
        return evaluate_science(paths["case"], data, paper_path=paths["paper"])[0]
    return evaluate_science(paths["case"], data)[0]


def _qualify(row, prefix, run):
    row = dict(row)
    row["id"] = f"{prefix}.{row['id']}"
    inputs = run["inputs"]
    aliases = {alias: inputs.get(role, alias) for alias, role in
               (("SCRIPT", "script"), ("SHOT", "shot"), ("PROFILE", "suite_profile"),
                ("GLOBALS", "globals"), ("CONNECTION", "connection"), ("CASE", "case"),
                ("BATCH", "case"), ("PAPER", "paper"))}
    aliases["STUDY"] = "@study"
    if run["kind"] == "rabi-square-v1":
        aliases = {"STUDY": "@study"}
    row["locations"] = [dict(loc, source_id=aliases.get(loc["source_id"], loc["source_id"]))
                        if loc.get("source_id") else loc for loc in row.get("locations", [])]
    for field in ("blocked_by", "impact"):
        if field in row:
            row[field] = [f"{prefix}.{key}" for key in row[field]]
    row["recheck"] = f"lab check <study.lab> --explain {row['id']}"
    return row


def _case(root, i, run, available, stale):
    bad = {sid: stale[sid] for sid in run["inputs"].values() if sid in stale}
    if bad:
        return _diagnostic("SOURCE-001", "UNKNOWN", "实例必需的来源缺失或摘要已变更",
                           [{"source_id": sid} for sid in bad], actual=bad)
    try:
        expected = _projection(run, available)
        saved = read_json(_actual_file(root, ("cases", f"{i:04d}.json")))
        if project_digest(saved) != project_digest(expected):
            raise ValueError("候选形式化文件与清单、证据重建不一致")
        return _evaluate(run, expected, available)
    except FileNotFoundError:
        return _diagnostic("PROJECT-001", "UNKNOWN", "缺少本实例的形式化文件")
    except (ValueError, OSError) as exc:
        return _diagnostic("PROJECT-001", "INVALID", str(exc))
    except Exception as exc:
        return _diagnostic("PROJECT-001", "ERROR", f"实例检查异常 {type(exc).__name__}")


def _evaluate_runs(root, study, available, stale):
    findings, runs, required, missing = [], [], [], []
    leaves = {}
    used = set()
    for i, (eid, run) in enumerate(_runs(study), 1):
        prefix = f"{eid}.{run['id']}"
        used.update(run["inputs"].values())
        leaf = _case(root, i, run, available, stale)
        leaves[eid, run["id"]] = leaf
        minimum = _LAYOUTS.get(run["kind"], (None, None, ()))[2]
        # Native obligations are produced by the invoked checker. The scope can add
        # obligations, including an empirical requirement, but cannot subtract them.
        needed = list(dict.fromkeys([*minimum, *leaf.get("required", ()), *run["require"]]))
        rows = [_qualify(row, prefix, run) for row in leaf["findings"]]
        findings.extend(rows)
        keys = [f"{prefix}.{item}" for item in needed]
        statuses = {row["id"]: row["status"] for row in rows}
        unresolved = [key for key in keys if statuses.get(key) not in {"PASS", "FAIL"}]
        required.extend(keys)
        missing.extend(unresolved)
        first = next((row for row in rows if row["status"] == "FAIL"), None)
        outcome = leaf["overall"]
        if outcome == "PASS" and unresolved:
            outcome = "UNKNOWN"
        runs.append({"experiment_id": eid, "run_id": run["id"], "kind": run["kind"],
                     "overall": outcome, "technical": leaf.get("technical", "OK"), "required": keys,
                     "first_mismatch": first, "missing": unresolved,
                     "checked_scope": leaf.get("checked_scope", "PARTIAL"),
                     "first_blocker": next(iter(unresolved), None)})
    return findings, runs, required, missing, used, leaves


def _link_finding(id, status, message, *, blocked_by=(), **kwargs):
    from .suite.verify import finding

    row = finding(id, status, message, kind="WORKFLOW", **kwargs)
    row["blocked_by"] = list(blocked_by)
    row["recheck"] = f"lab check <study.lab> --explain {id}"
    return row


def _check_link(experiment, index, link, by_id, leaves, available):
    from fractions import Fraction
    from .ingest.files import read_source
    from .ingest.sequence import parse_sequence

    eid = experiment["id"]
    angle, shot = by_id[link["angle"]], by_id[link["shot"]]
    id = f"{eid}.{angle['id']}.STUDY-LINK"
    locations = [{"source_id": "@study", "span": f"/experiments/{index}/links"}]
    angle_items = {row["id"]: row["status"] for row in leaves[eid, angle["id"]]["findings"]}
    shot_leaf = leaves[eid, shot["id"]]
    request = shot_leaf.get("evidence", {}).get("requested_target_window")
    if request is None or any(angle_items.get(key) != "PASS" for key in ("SOURCE-001", "TIME-001")):
        return _link_finding(id, "UNKNOWN", "缺少可绑定的角度边沿、设备通道或唯一请求高窗",
                             locations=locations,
                             fix="提供已核对的方脉冲和对应 Suite 数字请求")
    sid = angle["inputs"]["sequence"]
    source = available[sid]
    pulse, _, _, _ = parse_sequence(read_source(source, source.parent), sid, include_tick_declaration=True)
    if pulse is None:
        return _link_finding(id, "UNKNOWN", "方脉冲不能重建", locations=locations)
    expected = {"clock": angle["binding"]["clock"], "tick_ns": link["tick_ns"],
                **{key: pulse[key] for key in ("channel", "start", "end")}}
    actual = {key: request[key] for key in expected}
    if "tick_seconds" in pulse:
        source_tick_ns = Fraction(pulse["tick_seconds"]) * 10**9
        if source_tick_ns != link["tick_ns"]:
            return _link_finding(id, "FAIL", "角度脚本声明的 tick 与关联时基不一致",
                                 locations=[*locations, {"source_id": sid, "line": pulse["tick_line"]}],
                                 expected=link["tick_ns"], actual=str(source_tick_ns),
                                 witness={"field": "tick_ns"})
    for key in ("clock", "tick_ns", "channel", "start", "end"):
        if expected[key] == actual[key]:
            continue
        if key in {"start", "end"}:
            edge = "on" if key == "start" else "off"
            locations.extend([pulse[f"{edge}_location"],
                              {"source_id": shot["inputs"]["script"], "line": request[f"{edge}_line"]}])
        elif key in {"clock", "tick_ns"}:
            locations.append({"source_id": shot["inputs"]["suite_profile"]})
        return _link_finding(id, "FAIL", "角度实例和设备请求的关联不一致", locations=locations,
                             expected=expected, actual=actual,
                             witness={"field": key, "angle": expected[key], "request": actual[key]},
                             fix="按原始实验条件核对同一时基、通道与门控边沿")
    compare = next((row for row in shot_leaf["findings"] if row["id"] == "SUITE-COMPARE"), {})
    if compare.get("status") != "PASS":
        return _link_finding(id, "UNKNOWN", "角度与请求边沿一致，编译链的对应仍缺证据",
                             locations=locations, expected=expected, actual=actual,
                             blocked_by=[f"{eid}.{shot['id']}.SUITE-COMPARE"],
                             fix="补齐独立编译配对与一致轨迹")
    return _link_finding(id, "PASS", "角度、请求和已配对编译载荷使用同一数字高窗",
                         locations=locations, expected=expected, actual=actual)


def _evaluate_links(study, leaves, available):
    for index, experiment in enumerate(study["experiments"]):
        pulse_runs = {run["id"]: run for run in experiment["runs"]
                      if run["kind"] in {"rabi-square-v1", "suite-shot-v1"}}
        if len({run["kind"] for run in pulse_runs.values()}) != 2:
            continue
        links = experiment.get("links", [])
        linked = {link[key] for link in links for key in ("angle", "shot")}
        unlinked = sorted(pulse_runs.keys() - linked)
        if unlinked:
            yield _link_finding(
                f"{experiment['id']}.STUDY-LINK", "UNKNOWN", "同一实验内的角度与编译时序缺少明确关联",
                locations=[{"source_id": "@study", "span": f"/experiments/{index}"}],
                actual={"unlinked": unlinked},
                fix="逐一指定 angle、shot 与共同 tick_ns，并由验收方核对共同时间原点")
        for link in links:
            yield _check_link(experiment, index, link, pulse_runs, leaves, available)


def check_study(root, expected=None, *, filtered=False):
    raw, study = _load_manifest(_actual_file(root, ("study.json",)))
    actual = sha256(raw).hexdigest()
    if expected is not None and (not _SHA.fullmatch(expected) or expected != actual):
        report = _diagnostic("SCOPE-001", "INVALID", "研究清单与工程外确认的 SHA-256 不符")
        report.update(schema_version=1, profile=PROFILE, sources=[], checked_scope="PARTIAL", exit_code=3,
                      root_causes=["SCOPE-001"], runs=[],
                      acceptance=acceptance(expected=expected, actual=actual, reasons=["SCOPE_DIGEST_MISMATCH"]))
        return report
    _validate(study)
    snapshot = root / "source"
    with TemporaryDirectory(prefix="lab-study-") as temporary:
        available, stale = _sources(study, snapshot, Path(temporary))
        findings, runs, required, missing, used, leaves = _evaluate_runs(root, study, available, stale)
        links = list(_evaluate_links(study, leaves, available))
        findings.extend(links)
        required.extend(row["id"] for row in links)
        missing.extend(row["id"] for row in links if row["status"] == "UNKNOWN")
    _, last_stale = _sources(study, snapshot)
    if last_stale != stale or _load_manifest(_actual_file(root, ("study.json",)))[0] != raw:
        raise ValueError("检查期间清单或来源发生变化，请重新核验")

    excluded = sorted(set(study["sources"]) - used)
    reasons = []
    if expected is None:
        reasons.append("SCOPE_NOT_CONFIRMED")
    if filtered:
        reasons.append("PARTIAL_CHECK")
    if excluded:
        reasons.append("UNASSIGNED_SOURCE")
    if missing:
        reasons.append("UNRESOLVED_REQUIRED")
    outcomes = {run["overall"] for run in runs}
    outcomes.update(row["status"] for row in links)
    if outcomes & {"INVALID", "ERROR"}:
        overall = "ERROR" if "ERROR" in outcomes else "INVALID"
    elif "FAIL" in outcomes:
        overall = "FAIL"
    elif reasons or outcomes != {"PASS"}:
        overall = "UNKNOWN"
    else:
        overall = "PASS"
    exit_code = {"INVALID": 3, "ERROR": 3, "FAIL": 1, "UNKNOWN": 2, "PASS": 0}[overall]
    rank = {"ERROR": 0, "INVALID": 0, "FAIL": 1, "UNKNOWN": 2, "UNSUPPORTED": 2,
            "CONDITIONAL": 2, "NOT_RUN": 3, "PASS": 4}
    findings.sort(key=lambda row: rank.get(row["status"], 3))
    sources = [{"id": "@study", "path": "study.json"}]
    sources.extend({"id": sid, "path": "source/" + record["path"]}
                   for sid, record in study["sources"].items())
    return {"schema_version": 1, "profile": PROFILE, "technical": overall if exit_code == 3 else "OK",
            "overall": overall, "exit_code": exit_code,
            "checked_scope": "PARTIAL" if filtered or missing or excluded or expected is None else "FULL",
            "scope": "清单声明的离线实例及命题",
            "sources": sources, "required": required, "findings": findings, "runs": runs,
            "coverage": {"declared_runs": len(runs), "checked_runs": sum(
                run["overall"] in {"PASS", "FAIL"} and not run["missing"] for run in runs)},
            "root_causes": [row["id"] for row in findings if row["id"] in missing
                            or not row.get("out_of_scope") and rank.get(row["status"], 3) < 3],
            "first_mismatch": next((row for row in findings if row["status"] == "FAIL"), None),
            "first_blocker": next(iter(missing), None),
            "acceptance": acceptance(required, missing=missing, excluded=excluded, reasons=reasons,
                                     expected=expected, actual=actual, eligible=overall == "PASS",
                                     declared=expected is not None)}
