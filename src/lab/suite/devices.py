"""Offline decoding for an explicitly attested subset of labscript device layouts."""
from fractions import Fraction
from math import inf, isfinite, ulp
from numbers import Integral
import re

DDS_LAYOUT = "novatech-ea31611"
CAMERA_LAYOUT = "triggerable-camera-ea31611"
FUNCTION_LAYOUT = "functionrunner-ea31611"
MAX_ROWS = 16384
MAX_TICK = 10**15
_LAYOUTS = {
    "dds": (DDS_LAYOUT, ("TABLE_DATA", "STATIC_DATA")),
    "camera": (CAMERA_LAYOUT, ("EXPOSURES",)),
    "awg": (FUNCTION_LAYOUT, ("FUNCTION_TABLE",)),
}


def _device_configs(profile):
    for group, (layout, names) in _LAYOUTS.items():
        entries = profile.get(group, {})
        if not isinstance(entries, dict):
            raise ValueError(f"{group} must be a device configuration map")
        for name, config in entries.items():
            if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                raise ValueError("device name must be a Labscript identifier")
            if not isinstance(config, dict):
                raise ValueError("device configuration must be an object")
            yield group, name, config, layout, names


def device_dataset_paths(profile):
    """Return literal dataset paths for the attested layouts."""
    return sorted({f"/devices/{name}/{field}"
                   for _, name, cfg, layout, fields in _device_configs(profile)
                   if cfg.get("layout") == layout for field in fields})


def _tick(value):
    if isinstance(value, bool) or not isinstance(value, Integral) or not 0 <= value <= MAX_TICK:
        raise ValueError("invalid integer tick")
    return int(value)


def _record_table(table, field_types, max_rows=MAX_ROWS):
    if (table.ndim != 1 or len(table) > max_rows or
        table.dtype.names is None or set(table.dtype.names) != set(field_types)):
        raise ValueError("unsupported table shape or fields")
    for name, kind in field_types.items():
        dtype = table.dtype[name]
        if dtype.subdtype or dtype.kind not in kind:
            raise ValueError(f"unsupported dtype for {name}")
        if dtype.kind in {"S", "U"} and dtype.itemsize > 4096:
            raise ValueError("overlong fixed-width field")


def _unsigned_fields(table, channels):
    keys = {f"{field}{i}": "u" for i in channels for field in ("freq", "amp", "phase")}
    _record_table(table, keys)
    if any(table.dtype[k].itemsize != (4 if k.startswith("freq") else 2) for k in keys):
        raise ValueError("unexpected DDS word size")


def _event(channel, tick, kind, value, location):
    return {"channel": channel, "tick": tick, "kind": kind,
            "value": value, "location": location}


def _gap(name, reason, message, location):
    return {"id": f"{name}-{reason}", "reason": reason,
            "message": message, "location": location}


def _register(row, index, phase_mode):
    f, a, p = (int(row[f"{key}{index}"]) for key in ("freq", "amp", "phase"))
    # Quantization can round a phase immediately below 360 degrees to word 16384.
    if not 1 <= f <= 1_710_000_000 or a > 1023 or p > 16384:
        raise ValueError("DDS word exceeds its compiler domain")
    return {"frequency_word": f, "amplitude_word": a, "phase_word": p,
            "frequency_hz": str(Fraction(f, 10)), "normalized_amplitude": str(Fraction(a, 1023)),
            "phase_turns_mod_1": str(Fraction(p % 16384, 16384)), "phase_mode": phase_mode}


def _dds(tables, name, cfg, clocks):
    base = f"/devices/{name}"
    dynamic, static = (base + "/" + key for key in ("TABLE_DATA", "STATIC_DATA"))
    mode, phase = cfg.get("update_mode"), cfg.get("phase_mode")
    if mode not in ("synchronous", "asynchronous") or phase not in ("continuous", "aligned"):
        raise ValueError("update_mode and phase_mode require explicit evidence")
    repeated = cfg.get("first_line_repeat")
    if type(repeated) is not bool:
        raise ValueError("first_line_repeat requires explicit evidence")
    expected_edge = "rising" if mode == "synchronous" else "falling"
    if cfg.get("clock_edge") != expected_edge or cfg.get("clock") not in clocks:
        raise ValueError(f"missing verified {expected_edge} clock mapping")
    ticks = [_tick(tick) for tick in clocks[cfg["clock"]]]
    if any(t1 >= t2 for t1, t2 in zip(ticks, ticks[1:])):
        raise ValueError("duplicate or nonmonotonic DDS update tick")
    minimum = cfg.get("minimum_update_ticks")
    if minimum is not None:
        minimum = _tick(minimum)
        for t1, t2 in zip(ticks, ticks[1:]):
            if t2 - t1 < minimum:
                issue = _gap(name, "DDS_UPDATE_EARLY",
                             f"DDS update interval [{t1}, {t2}] is shorter than {minimum} ticks", dynamic)
                issue.update(status="FAIL", witness={"edge": expected_edge, "tick": t2,
                                                     "earliest_tick": t1 + minimum})
                return [], [issue]
    channels = cfg.get("channels")
    if (not isinstance(channels, list) or not channels or
        any(type(c) is not int or c not in (0, 1) for c in channels) or
        len(channels) != len(set(channels))):
        raise ValueError("declare connected dynamic channels explicitly")
    table = tables[dynamic]
    _unsigned_fields(table, (0, 1))
    offset = int(mode == "asynchronous" or repeated)
    if not ticks or len(table) != len(ticks) + offset:
        raise ValueError("DDS compiled rows and independently decoded clock do not align")
    if offset and table[0] != table[1]:
        raise ValueError("DDS compiled prepended row is not an exact duplicate at index 0")
    events = [_event(f"{name}:{channel}", tick, "dds_register",
                     _register(table[i + offset], channel, phase), f"{dynamic}[{i + offset}]")
              for i, tick in enumerate(ticks) for channel in channels]
    gaps = [_gap(name, "DDS_OUTPUT_UNVERIFIED", "缺少 DDS 载荷实际加载、有效生效沿或相位响应的证据", dynamic)]
    static_channels = cfg.get("static_channels", [])
    if (not isinstance(static_channels, list) or
        any(type(c) is not int or c not in (2, 3) for c in static_channels) or
        len(static_channels) != len(set(static_channels))):
        raise ValueError("invalid registered static channel list")
    if static in tables:
        static_table = tables[static]
        _unsigned_fields(static_table, (2, 3))
        if len(static_table) != 1:
            raise ValueError("DDS static table requires exactly one row")
        values = {str(ch): _register(static_table[0], ch, phase) for ch in static_channels}
        if values:
            # A clockless static setting belongs to the prepare phase. Zero here
            # indexes a configuration record; it is not a physical transition.
            events.append(_event(name, 0, "dds_static_config", values, f"{static}[0]"))
    elif static_channels:
        gaps.append(_gap(name, "DDS_STATIC_TABLE_MISSING", "缺少静态通道配置载荷", static))
    return events, gaps


def _seconds_as_ticks(stored_value, period, allow_zero):
    value = float(stored_value)
    if not isfinite(value) or value < 0 or (not allow_zero and value == 0):
        raise ValueError("invalid camera trigger time or duration")
    exact = Fraction.from_float(value)
    nearest = round(exact / period)
    if abs(exact - nearest * period) > Fraction.from_float(ulp(value)):
        raise ValueError("camera time is not representable on the attested tick")
    return _tick(nearest)


def _label(value):
    if isinstance(value, bytes):
        value = value.decode("utf-8")
    if not isinstance(value, str) or not 1 <= len(value) <= 256 or not value.isprintable():
        raise ValueError("invalid camera label")
    return value


def _camera(tables, name, cfg):
    path = f"/devices/{name}/EXPOSURES"
    table = tables[path]
    _record_table(table, {"t": "f", "name": "SUO", "frametype": "SUO", "trigger_duration": "f"})
    if any(table.dtype[k].itemsize != 8 for k in ("t", "trigger_duration")):
        raise ValueError("camera table must use float64 times")
    unit = cfg.get("tick_seconds")
    if not isinstance(unit, str) or len(unit) > 64:
        raise ValueError("camera tick period must be an explicit rational string")
    period = Fraction(unit)
    if period <= 0:
        raise ValueError("positive camera tick period required")
    recovery = cfg.get("recovery_ticks")
    recovery = _tick(recovery) if recovery is not None else None
    records = []
    for index, row in enumerate(table):
        tick = _seconds_as_ticks(row["t"], period, True)
        width = _seconds_as_ticks(row["trigger_duration"], period, False)
        if not width:
            raise ValueError("camera trigger width must be positive")
        records.append(_event(name, tick, "camera_trigger_request",
                              {"trigger_duration_ticks": width, "name": _label(row["name"]),
                               "frametype": _label(row["frametype"])}, f"{path}[{index}]"))
    chronological = sorted(records, key=lambda event: event["tick"])
    gaps = []
    for left, right in zip(chronological, chronological[1:]):
        earliest = left["tick"] + left["value"]["trigger_duration_ticks"] + (recovery or 0)
        if earliest > right["tick"]:
            gaps.append(_gap(name, "CAMERA_TRIGGER_CONFLICT", "相邻触发缺少声明的恢复间隔",
                             right["location"]))
            break
    gaps.append(_gap(name, "CAMERA_EXPOSURE_UNVERIFIED",
                     "EXPOSURES 保存请求触发及帧标签，缺少实际曝光与历史帧配对证据", path))
    return records, gaps


def plan_awg(rows, trigger_tick):
    """Pure two-channel request planning. Null entries are disabled."""
    trigger = _tick(trigger_tick)
    if not isinstance(rows, list) or len(rows) > MAX_ROWS:
        raise ValueError("AWG rows must be a bounded pair list")
    cursors = [0, 0]
    segments = []
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or set(row) != {"channels"}:
            raise ValueError("invalid AWG row")
        pair = row["channels"]
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError("AWG row needs two explicit channels")
        for channel, entry in enumerate(pair):
            if entry is None:
                continue
            if not isinstance(entry, dict) or set(entry) != {"wait_ticks", "width_ticks"}:
                raise ValueError("invalid AWG channel row")
            wait, width = (_tick(entry[key]) for key in ("wait_ticks", "width_ticks"))
            start = _tick(trigger + cursors[channel] + wait)
            end = _tick(start + width)
            if width:
                segments.append({"channel": channel, "row": i, "start_tick": start, "end_tick": end})
            cursors[channel] = end - trigger
    return {"channel_durations": cursors, "stop_tick": trigger + max(cursors), "segments": segments}


def check_azimuth_mapping(samples, *, phase_only):
    """Test injectivity at fixed nonzero radius, using exact turns modulo one."""
    if phase_only is not True:
        return {"status": "UNKNOWN", "reason": "ALTERNATIVE_ENCODING_UNRESOLVED"}
    seen = {}
    comparable = set()
    for index, row in enumerate(samples):
        if not isinstance(row, dict) or set(row) != {"radius", "azimuth_turns", "effective_phase_turns"}:
            raise ValueError("方位行需要半径、输入方位和有效相位")
        if any(type(v) not in (int, str) or not re.fullmatch(r"-?\d{1,16}(?:/[1-9]\d{0,15})?", str(v))
               for v in row.values()):
            raise ValueError("方位数据需要有界有理数")
        radius = Fraction(row["radius"])
        if radius <= 0:
            raise ValueError("方位检验需要正半径")
        angle = Fraction(row["azimuth_turns"]) % 1
        key = (radius, Fraction(row["effective_phase_turns"]) % 1)
        if key in seen and seen[key][1] != angle:
            first, previous = seen[key]
            return {"status": "FAIL", "reason": "AZIMUTH_COLLISION",
                    "witness": {"indices": [first, index], "radius": str(radius),
                                "angles": [str(previous), str(angle)], "phase": str(key[1])}}
        seen[key] = (index, angle)
        comparable.add((radius, angle))
    distinct = len(comparable) > len({radius for radius, _ in comparable})
    return {"status": "PASS" if distinct else "UNKNOWN", "scope": "sampled injectivity"}


def _awg(tables, name, cfg):
    path = f"/devices/{name}/FUNCTION_TABLE"
    gaps = []
    if "rows" in cfg:
        plan_awg(cfg["rows"], cfg.get("trigger_tick"))
    if "azimuth_samples" in cfg:
        mapping = check_azimuth_mapping(cfg["azimuth_samples"], phase_only=cfg.get("phase_only"))
        if mapping["status"] == "FAIL":
            issue = _gap(name, mapping["reason"], "不同方位共用相同有效相位", path)
            issue.update(status="FAIL", witness=mapping["witness"])
            gaps.append(issue)
    if path in tables:
        table = tables[path]
        _record_table(table, {"t": "f", "name": "SUO", "source": "SUO",
                              "args": "SUO", "kwargs": "SUO"})
        stages = [float(t) for t in table["t"]]
        if any(stage not in (-inf, inf) for stage in stages):
            raise ValueError("unknown FunctionRunner callback stage")
        if stages != sorted(stages):
            raise ValueError("unexpected callback group ordering")
        gaps.append(_gap(name, "AWG_CALLBACK_ONLY",
                         f"有 {stages.count(-inf)} 个启动回调与 {stages.count(inf)} 个停止回调，"
                         "缺少已装载波形摘要、完成回执和硬触发生效证据", path))
    else:
        gaps.append(_gap(name, "AWG_CALLBACK_TABLE_MISSING",
                         "缺少可安全读取的回调阶段表与外部 AWG 波形/装载证据", path))
    return [], gaps


def decode_devices(tables, profile, clocks):
    """Decode supported records and describe gaps independently per device."""
    events, findings = [], []
    for group, name, cfg, layout, _ in _device_configs(profile):
        path = f"/devices/{name}"
        if cfg.get("layout") != layout:
            findings.append(_gap(name, "DEVICE_LAYOUT_UNVERIFIED", "设备插件布局尚未绑定至审计版本", path))
            continue
        try:
            if group == "dds":
                decoded, gaps = _dds(tables, name, cfg, clocks)
            elif group == "camera":
                decoded, gaps = _camera(tables, name, cfg)
            else:
                decoded, gaps = _awg(tables, name, cfg)
        except KeyError:
            findings.append(_gap(name, "DEVICE_DATASET_MISSING", "缺少该设备的可读编译载荷表", path))
            continue
        except (ValueError, TypeError, OverflowError) as exc:
            findings.append(_gap(name, "DEVICE_DECODE_UNSUPPORTED", f"无法按已选布局解码。{exc}", path))
            continue
        events.extend(decoded)
        findings.extend(gaps)
    return sorted(events, key=lambda e: (e["tick"], e["channel"], e["kind"])), findings
