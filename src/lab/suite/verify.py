"""Pair read-only evidence, decode the admission profile, and compare effective traces."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import re

import numpy as np

from lab.contract import read_json
from .clocks import decode_clock
from .compare import first_mismatch
from .devices import decode_devices, device_dataset_paths
from .hdf import inspect_h5
from .ni import decode_ni
from .profile import pair, read_profile, verify_inventory
from .request import TIME_UNITS_NS, parse_requests, read_script

# Actual compiler/Worker format used by the end-to-end fixture. Physical
# clock-mode parameters remain declared inputs to the comparison.
CORE_VERSIONS = {"labscript":"3.4.2","labscript_devices":"3.3.0"}


def finding(id, status, message, *, locations=(), actual=None, expected=None,
            witness=None, fix=None, kind="WORKFLOW"):
    return {"id":id,"status":status,"message":message,"locations":list(locations),
            "actual":actual,"expected":expected,"witness":witness,
            "fix":fix,"evidence_kind":kind}


def _loc(source_id, *, line=None, span=None):
    loc = {"source_id":source_id}
    if line:
        loc["line"] = line
    if span:
        loc["span"] = span
    return loc


def _gap(gap, source_id):
    return finding(gap["id"],gap.get("status", "UNKNOWN"),gap["message"],kind="SOURCE",
                   witness=gap.get("witness"),
                   locations=[_loc(source_id,span=gap.get("location"))],
                   actual=gap["reason"])


def _ni_paths(profile):
    return {f"/devices/{device['device']}/{key}" for device in profile.get("ni", [])
            for field,key in (("digital","DO"),("analog","AO")) if device.get(field)}


def _paths(profile):
    if profile is None:
        return ()
    return sorted({clock["dataset"] for clock in profile.get("clocks", [])}
                  | _ni_paths(profile) | set(device_dataset_paths(profile)))


def _forbidden_link(path):
    return path.is_symlink() or getattr(path,"is_junction",lambda:False)()


def _expected_globals(path, shot_digest):
    if path is None:
        return None, None
    if _forbidden_link(path):
        raise ValueError("参数输入需要是实际文件")
    if path.suffix.lower() in (".h5",".hdf5",".hdf"):
        metadata = inspect_h5(path)
        if shot_digest and metadata.get("archive_sha256") == shot_digest:
            raise ValueError("不能将待验 shot 或相同副本用作独立展开参数")
        values = metadata.get("globals") if metadata["kind"] != "unreadable" else None
        if values is None:
            return None, finding("SUITE-GLOBALS","UNKNOWN",
                "给定参数文件没有可安全读取的已展开值。Runmanager 配方不能代替该 shot 取值",
                locations=[_loc("GLOBALS",span="/globals")], actual=metadata["kind"],kind="SOURCE")
        return values, finding("SUITE-GLOBALS","PASS","读到独立提供的已展开参数",
                              locations=[_loc("GLOBALS",span="/globals")],
                              actual={"count":len(values)},kind="SOURCE")
    values = read_json(path)
    if not isinstance(values, dict):
        raise ValueError("展开参数需为 JSON 对象或带展开值的 HDF5")
    return values, finding("SUITE-GLOBALS","PASS","读到独立提供的已展开参数",
                           locations=[_loc("GLOBALS")],actual={"count":len(values)},kind="SOURCE")


def _decode(profile, shot):
    tables = shot["tables"]
    clocks = {}
    gaps = []
    ni_events = []
    bound = {}
    for clock in profile.get("clocks", []):
        try:
            clocks.update(decode_clock(tables.get(clock["dataset"]),clock))
        except ValueError as exc:
            gaps.append(finding(f"CLOCK-{len(gaps)+1:03d}","UNKNOWN",str(exc),
                                locations=[_loc("SHOT",span=clock["dataset"])]))
    for device in profile.get("ni", []):
        mappings = {**device.get("digital", {}), **device.get("analog", {})}
        try:
            paths = {key: f"/devices/{device['device']}/{key}" for field,key in
                     (("digital","DO"),("analog","AO")) if device.get(field)}
            data = {k:tables[v] for k,v in paths.items() if v in tables}
            ni_events.extend(decode_ni(data,device,clocks))
            for channel in mappings:
                bound[channel]=clocks[device["clock_id"]][0]
        except ValueError as exc:
            gaps.append(finding(f"NI-{len(gaps)+1:03d}","UNKNOWN",str(exc),
                                locations=[_loc("SHOT",span=f"/devices/{device['device']}")]))
    extra, device_gaps = decode_devices(tables,profile,clocks)
    for i,gap in enumerate(device_gaps,1):
        row = _gap(gap,"SHOT")
        row["id"] = f"DEVICE-{i:03d}"
        gaps.append(row)
    return ni_events, extra, bound, gaps, clocks


def _missing_edge_sample(request, profile, clocks, shot):
    """An unchanged DO sample has no event. Keep its real table location."""
    if request["kind"] != "digital":
        return None
    for device in profile["ni"]:
        port = device.get("digital", {}).get(request["channel"])
        if port is None:
            continue
        ticks = clocks[device["clock_id"]]
        if request["tick"] not in ticks[:-1]:
            return None
        index = ticks.index(request["tick"])
        field, line = port.split("/line")
        dataset = f"/devices/{device['device']}/DO"
        word = int(shot["tables"][dataset][field][index])
        return {"channel": request["channel"], "tick": request["tick"], "kind": "digital",
                "value": bool(word & (1 << int(line))), "word": word, "port": port,
                "location": f"{dataset}[{index}].{field}", "sample_only": True}
    return None


def _scope(request, bound):
    """Require an explicit initial condition and exact float32 AO encoding."""
    rows_by_channel = defaultdict(list)
    for event in request:
        rows_by_channel[event["channel"]].append(event)
    allowed = []
    gaps = []
    for name,rows in sorted(rows_by_channel.items()):
        first = min(rows,key=lambda x:x["tick"])
        location = [_loc("SCRIPT",line=first["line"])]
        if name not in bound:
            gaps.append((name,location,"没有经独立验证的已解码端口"))
        elif first["tick"] != bound[name]:
            gaps.append((name,location,"缺少首个采样 tick 的显式初值，无法判断首沿"))
        elif any(row["kind"]=="analog" and not _exact_float32(row["value"]) for row in rows):
            gaps.append((name,location,"AO 请求不是精确 float32，当前配置未验证舍入规则"))
        else:
            allowed.extend(rows)
    for name in sorted(bound.keys() - rows_by_channel.keys()):
        gaps.append((name,[_loc("PROFILE")],"已配置的端口没有独立请求轨迹"))
    return allowed,gaps


def _exact_float32(value):
    exact = Fraction(value)
    try:
        with np.errstate(over="ignore"):
            rounded = float(np.float32(float(exact)))
        return Fraction(rounded) == exact
    except (OverflowError,ValueError):
        return False


def _legacy_width(target):
    if (not isinstance(target, dict) or set(target) != {"channel", "width_ticks"}
            or not isinstance(target["channel"], str) or not target["channel"]
            or type(target["width_ticks"]) is not int or target["width_ticks"] <= 0):
        raise ValueError("目标需要数字通道及正整数 width_ticks")
    return target["width_ticks"]


def _high_window(channel, decoded):
    rows = [r for r in decoded if r["channel"] == channel and r["kind"] == "digital"]
    levels = [row["value"] for row in rows]
    if levels not in ([True, False], [False, True, False]):
        return None
    return rows[-2], rows[-1]


def _requested_window_evidence(profile, target, requested):
    """Expose the exact source window and its declared NI clock for study links."""
    channel = target["channel"]
    device = next((ni for ni in profile.get("ni", []) if channel in ni.get("digital", {})), None)
    rows = sorted((row for row in requested if row["channel"] == channel),
                  key=lambda row: row["tick"])
    window = _high_window(channel, rows)
    if device is None or window is None or len({row["tick"] for row in rows}) != len(rows):
        return None
    start, end = window
    return {"channel": channel, "clock": device["clock_id"], "tick_ns": profile["tick_ns"],
            "start": start["tick"], "end": end["tick"],
            "on_line": start["line"], "off_line": end["line"]}


def _pulse_target(target, decoded):
    """Independent fixed-width goal on one reconstructed digital high window."""
    target_width = _legacy_width(target)
    window = _high_window(target["channel"], decoded)
    if window is None:
        return finding("SUITE-TARGET", "UNKNOWN", "目标通道缺少唯一完整高电平窗", expected=target)
    start, end = window
    width = end["tick"] - start["tick"]
    matched = width == target_width
    return finding("SUITE-TARGET", "PASS" if matched else "FAIL", "独立目标和编译脉宽比较",
                   expected=target, actual={"width_ticks": width},
                   locations=[_loc("PROFILE", span="/pulse_target"), _loc("SHOT", span=end["location"])],
                   witness=None if matched else {"start": start["tick"], "end": end["tick"],
                                                 "delta_ticks": width-target_width})


_EXACT_VALUE = re.compile(r"[0-9]{1,20}(?:\.[0-9]{1,20}|/[1-9][0-9]{0,19})?")


def validate_independent_target(target):
    """Validate a declared high-window duration and return exact value and tolerance."""
    if (not isinstance(target, dict)
            or set(target) != {"quantity", "channel", "unit", "value", "tolerance"}
            or target["quantity"] != "high_width"
            or not isinstance(target["channel"], str)
            or not 0 < len(target["channel"]) <= 128
            or not isinstance(target["unit"], str)
            or target["unit"] not in (*TIME_UNITS_NS, "tick")):
        raise ValueError("独立目标需要数字通道、high_width 和受支持时间单位")
    amounts = (target["value"], target["tolerance"])
    if any(not isinstance(item, str) or not _EXACT_VALUE.fullmatch(item) for item in amounts):
        raise ValueError("独立目标与容差需要非负有理数字符串")
    value, tolerance = map(Fraction, amounts)
    if value <= 0:
        raise ValueError("独立目标脉宽必须为正")
    return value, tolerance


def _exact_high_width(target, profile, decoded):
    value, tolerance = validate_independent_target(target)
    channel, unit = target["channel"], target["unit"]
    locations = [_loc("STUDY", span="/target")]
    if profile is not None:
        tick_ns = profile["tick_ns"]
        unit_ns = tick_ns if unit == "tick" else TIME_UNITS_NS[unit]
        if "pulse_target" in profile:
            legacy = profile["pulse_target"]
            legacy_ticks = _legacy_width(legacy)
            if (legacy["channel"] != channel or legacy_ticks * tick_ns != value * unit_ns
                    or tolerance != 0):
                raise ValueError("独立目标与配置的 pulse_target 冲突")
    window = _high_window(channel, decoded)
    if window is None or profile is None:
        return finding("SUITE-TARGET", "UNKNOWN", "缺少目标通道唯一完整高电平窗或已配对时基",
                       locations=locations, expected=target)
    start, end = window
    width = end["tick"] - start["tick"]
    width_ns = width * tick_ns
    actual = Fraction(width_ns, unit_ns)
    delta = actual - value
    matched = abs(delta) <= tolerance
    locations.append(_loc("SHOT", span=end["location"]))
    return finding("SUITE-TARGET", "PASS" if matched else "FAIL", "独立目标和编译脉宽精确比较",
                   locations=locations, expected=target,
                   actual={"channel": channel, "value": str(actual), "unit": unit,
                           "width_ticks": width, "width_ns": width_ns},
                   witness=None if matched else {
                       "start": start["tick"], "end": end["tick"], "unit": unit, "delta": str(delta),
                       "delta_ns": str(delta * unit_ns), "delta_ticks": str(delta * unit_ns / tick_ns),
                   })


def _normalized_kind(value):
    return value in {"CONNECTION_MISMATCH","GLOBALS_MISMATCH","VERSION_MISMATCH","SCRIPT_MISMATCH"}


def evaluate_suite(source: Path, *, shot_path=None, profile_path=None, globals_path=None, connection_path=None,
                   independent_target=None):
    paths = {"SCRIPT":source, "SHOT":shot_path, "PROFILE":profile_path,
             "GLOBALS":globals_path, "CONNECTION":connection_path}
    sources = [{"id":k,"path":p.name} for k,p in paths.items() if p is not None]
    evidence = {}
    findings=[]
    for path in paths.values():
        if path is not None and _forbidden_link(path):
            raise ValueError("证据入口不能是符号链接或联接")
    script, initial_digest = read_script(source)
    evidence["source_sha256"] = initial_digest
    profile = read_profile(profile_path) if profile_path else None
    if profile is None:
        findings.append(finding("SUITE-PROFILE","UNKNOWN","缺少可配对的设备配置与物理时钟参数",
                                kind="SOURCE"))
    shot = inspect_h5(shot_path, _paths(profile)) if shot_path else {}
    shot_digest = shot.get("archive_sha256")
    expected_globals, globals_finding = _expected_globals(globals_path, shot_digest)
    if globals_finding:
        findings.append(globals_finding)
    if connection_path:
        connection = inspect_h5(connection_path)
        if shot_digest and connection.get("archive_sha256") == shot_digest:
            raise ValueError("不能将待验 shot 或相同副本用作独立连接表")
        connection_digest = connection.get("connection_sha256") if connection["kind"]!="unreadable" else None
        evidence["independent_connection_sha256"] = connection_digest
        if connection_digest is None:
            findings.append(finding("SUITE-CONNECTION","UNKNOWN","给定文件没有可核对的连接表",
                                    locations=[_loc("CONNECTION",span="/connection table")]))
        elif profile is not None:
            if profile.get("connection_sha256",connection_digest) != connection_digest:
                raise ValueError("设备配置的连接表摘要与独立输入不一致")
            profile = {**profile,"connection_sha256":connection_digest}
    evidence["shot"] = {k:shot[k] for k in
        ("kind","script_sha256","connection_sha256","compiled_sha256","archive_sha256",
         "append_layers","plugin_versions") if k in shot}
    # Wrong identity is a rejected candidate, not a difference between time tracks.
    pair_gaps=pair(source,shot,expected_globals,profile)
    for gap in pair_gaps:
        row = _gap(gap,"SHOT")
        if gap["id"] == "PAIR-PAYLOAD" and not shot_path:
            row["message"]="未提供可归属于所选源码的历史编译 HDF5"
        if _normalized_kind(gap["reason"]):
            row["message"]="所选 HDF5 配对未通过。"+row["message"]
        findings.append(row)
    paired = not any(row["status"] != "PASS" for row in findings)
    if paired:
        findings.append(finding("SUITE-PAIR","PASS","源码、展开参数、连接表和版本均与输入证据一致",
                                locations=[_loc("SCRIPT"),_loc("SHOT")],kind="SOURCE"))
    requested, source_gap = parse_requests(script,profile["tick_ns"] if profile else 1,
                                           expanded_globals=expected_globals,config=profile)
    if source_gap:
        findings.append(finding("SUITE-REQUEST","UNKNOWN",source_gap["message"],
                                locations=[_loc("SCRIPT",line=source_gap["line"])],
                                actual=source_gap["reason"]))
    else:
        findings.append(finding("SUITE-REQUEST","PASS","已静态重建支持范围内的请求轨迹",
                                locations=[_loc("SCRIPT")],actual={"event_count":len(requested)}))

    decoded = []
    extra = []
    mismatch = None
    compare_blockers = []
    if not paired:
        compare_blockers.append("需补齐配对证据")
    else:
        inventory_gaps = verify_inventory(profile,shot)
        findings.extend(_gap(g,"SHOT") for g in inventory_gaps)
        if inventory_gaps:
            compare_blockers.append("端口或时钟未通过连接表核对")
    if profile is not None and any(profile.get("plugin_versions",{}).get(k) != v
                                   for k,v in CORE_VERSIONS.items()):
        compare_blockers.append("当前 Prawn 与 NI 适配器需要配对的 3.4.2 / 3.3.0")
    if not compare_blockers:
        decoded, extra, bound, decode_gaps, clocks = _decode(profile,shot)
        findings.extend(decode_gaps)
        if decode_gaps:
            compare_blockers.append("至少一种设备或模式的证据仍不完整")
        if extra:
            findings.append(finding("SUITE-DEVICE","UNKNOWN",
                "已解码寄存器或相机触发，缺少独立的源操作、装载或响应对应",
                actual={"decoded_event_count":len(extra)}))
            compare_blockers.append("附加设备仅解码，缺少完整的两侧映射")
        if not source_gap:
            allowed, unbound = _scope(requested,bound)
            for i,(channel,locations,message) in enumerate(unbound,1):
                findings.append(finding(f"SCOPE-{i:03d}","UNKNOWN",message,
                                        locations=locations,actual=channel))
            if unbound:
                compare_blockers.append("至少一个通道不在可比较范围内")
            if allowed:
                mismatch=first_mismatch(allowed,decoded)
                if mismatch and mismatch["reason"] == "MISSING":
                    mismatch["compiled"] = _missing_edge_sample(mismatch["requested"], profile, clocks, shot)
            else:
                compare_blockers.append("没有可比较的请求与载荷通道")
    if source_gap:
        compare_blockers.append("存在未展开的源语句或输入")
    if mismatch:
        expected, actual = mismatch["requested"], mismatch["compiled"]
        locations = []
        if expected:
            locations.append(_loc("SCRIPT",line=expected["line"]))
        if actual:
            locations.append(_loc("SHOT",span=actual["location"]))
        findings.append(finding("SUITE-COMPARE","FAIL","找到请求与已配对的编译载荷的首个失配",
                                locations=locations,expected=expected,actual=actual,witness=mismatch,
                                fix="沿源码行号和 HDF5 样本索引核查首个边沿差异"))
    elif compare_blockers:
        findings.append(finding("SUITE-COMPARE","UNKNOWN","尚不能判定请求与编译载荷是否一致",
                                actual=compare_blockers,fix="先闭合来源、时钟和支持范围的缺口"))
    else:
        findings.append(finding("SUITE-COMPARE","PASS","在已声明的缓冲 DO/AO 范围内，独立轨迹一致",
                                expected={"source_events":len(requested)},
                                actual={"decoded_effective_events":len(decoded)}))
    target_mismatch = None
    if independent_target is not None:
        checked_target = _exact_high_width(independent_target, profile, decoded if not compare_blockers else [])
        findings.append(checked_target)
        if profile and not source_gap:
            evidence["requested_target_window"] = _requested_window_evidence(profile, independent_target, requested)
        if checked_target["status"] == "FAIL":
            target_mismatch = checked_target
    elif profile and "pulse_target" in profile:
        findings.append(_pulse_target(profile["pulse_target"], decoded if not compare_blockers else []))
    if read_script(source)[1] != initial_digest:
        raise ValueError("时序源码在核验期间变化。请重试")
    findings.append(finding("EMP-001","NOT_RUN","核验范围为命令和编译产物。未检验设备装载或实测",
                            kind="EMPIRICAL"))
    failures = [f["id"] for f in findings if f["status"] == "FAIL"]
    result = "FAIL" if failures else "PASS"
    if not failures and any(f["status"] != "PASS" for f in findings if f["id"] != "EMP-001"):
        result = "UNKNOWN"
    required = [f["id"] for f in findings if f["id"] != "EMP-001"]
    roots = [f["id"] for f in findings if f["status"] == "UNKNOWN" and f["id"]!="SUITE-COMPARE"]
    if result=="FAIL":
        roots = failures + roots
    elif result=="UNKNOWN" and not roots:
        roots.append("SUITE-COMPARE")
    return {"schema_version":1,"profile":"suite-shot-v1","technical":"OK",
            "overall":result,"checked_scope":"PARTIAL" if compare_blockers else "FULL",
            "exit_code":{"PASS":0,"FAIL":1,"UNKNOWN":2}[result],
            "scope":"已配对编译载荷与受限源码的轨迹一致性",
            "required":required,"findings":findings,"root_causes":roots,"sources":sources,
            "first_mismatch":mismatch,
            **({"first_target_mismatch": target_mismatch} if independent_target is not None else {}),
            "evidence":evidence}
