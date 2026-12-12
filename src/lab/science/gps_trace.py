"""Reconstruct bounded rectangular control from independently captured normalized rows."""

from fractions import Fraction
import re


OPERATIONS = frozenset({"SM", "MW1", "MW2", "MW3", "MW4", "CLEAR", "READ"})
MODES = frozenset({"P", "S", "H", "A", "B+", "B-"})
MAX_TICK = 10**12
MAX_EVENTS = 2048


def _object(value, keys, label):
    if not isinstance(value, dict) or set(value) != set(keys.split()):
        raise ValueError(f"{label} 的字段不符合公开格式")
    return value


def _int(value, label, minimum=0, maximum=MAX_TICK):
    if type(value) is not int or not minimum <= value <= maximum:
        raise ValueError(f"{label} 必须为 [{minimum}, {maximum}] 内整数")
    return value


def _rat(value, label):
    if type(value) is int and abs(value) <= 10**18:
        return Fraction(value)
    if (isinstance(value, str) and len(value) <= 80 and
            re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", value)):
        return Fraction(value)
    raise ValueError(f"{label} 需要精确有理数")


def _name(value, label):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,80}", value):
        raise ValueError(f"{label} 需要有效标识")
    return value


def _header(obj, label):
    if type(obj["schema_version"]) is not int or obj["schema_version"] != 1:
        raise ValueError(f"{label} 的版本不受支持")
    return _name(obj["profile_revision"], f"{label}.profile_revision"), _int(
        obj["tick_ns"], f"{label}.tick_ns", 1, 10**9)


def _calibration(cal):
    cal = _object(cal, "schema_version profile_revision tick_ns valid_ticks channels references",
                  "calibration")
    revision, period = _header(cal, "calibration")
    interval = cal["valid_ticks"]
    if not isinstance(interval, list) or len(interval) != 2:
        raise ValueError("calibration.valid_ticks 需为 [start,end]")
    start = _int(interval[0], "valid_ticks[0]")
    end = _int(interval[1], "valid_ticks[1]", start + 1)
    if not isinstance(cal["references"], dict) or len(cal["references"]) > 32:
        raise ValueError("calibration.references 需为有界对象")
    references = {}
    for label, raw in cal["references"].items():
        _name(label, "reference ID")
        ref = _object(raw, "origin_turns drift_hz mode", f"references.{label}")
        mode = ref["mode"]
        if mode not in ("pulse-latched", "continuous", None):
            raise ValueError(f"references.{label}.mode 不受支持")
        references[label] = {
            "origin": _rat(ref["origin_turns"], "origin_turns"),
            "drift": _rat(ref["drift_hz"], "drift_hz") if ref["drift_hz"] is not None else None,
            "mode": mode,
        }

    if not isinstance(cal["channels"], dict) or not 1 <= len(cal["channels"]) <= 32:
        raise ValueError("calibration.channels 需为非空有界对象")
    channels = {}
    for label, raw in cal["channels"].items():
        _name(label, "channel ID")
        if label in references:
            raise ValueError("控制通道与参考通道重名")
        operation = raw.get("operation") if isinstance(raw, dict) else None
        if not isinstance(operation, str) or operation not in OPERATIONS:
            raise ValueError(f"channels.{label}.operation 不受支持")
        keys = "operation modes setup_ticks"
        gain_key = "gain_rad_per_second_per_word" if operation == "SM" else "gain_hz_per_word"
        if operation != "CLEAR":
            keys += f" {gain_key} phase_modulus phase_sign reference"
        channel = _object(raw, keys, f"channels.{label}")
        modes = channel["modes"]
        if (not isinstance(modes, list) or not modes or len(modes) > len(MODES)
                or any(not isinstance(m, str) or m not in MODES for m in modes)
                or len(set(modes)) != len(modes)):
            raise ValueError(f"channels.{label}.modes 格式无效")
        checked = {"id": operation, "modes": list(modes),
                   "setup": _int(channel["setup_ticks"], "setup_ticks")}
        if operation != "CLEAR":
            ref = _name(channel["reference"], "reference")
            sign = _int(channel["phase_sign"], "phase_sign", -1, 1)
            if sign == 0:
                raise ValueError("phase_sign 必须为 ±1")
            checked.update(reference=ref, sign=sign,
                           modulus=_int(channel["phase_modulus"], "phase_modulus", 2, 2**32),
                           gain=_rat(channel[gain_key], gain_key))
        channels[label] = checked
    return revision, period, (start, end), channels, references


def reconstruct_trace(payload, calibration):
    """Rebuild gate windows, angles and phases while preserving row provenance."""
    payload = _object(payload, "schema_version profile_revision tick_ns epoch_tick prepared_total manifold events",
                      "payload")
    profile, tick_ns = _header(payload, "payload")
    epoch = _int(payload["epoch_tick"], "epoch_tick")
    total = _int(payload["prepared_total"], "prepared_total", 1, 10**9)
    manifold = payload["manifold"]
    if manifold not in ("F1", "F2"):
        raise ValueError("manifold 需要 F1 或 F2")
    events = payload["events"]
    if not isinstance(events, list) or not 1 <= len(events) <= MAX_EVENTS:
        raise ValueError("payload.events 需要非空有界列表")
    revision, cal_period, valid, channels, references = _calibration(calibration)
    operations = []

    def result(status, reason, message, witness=None):
        return {"status": status, "reason": reason, "message": message, "operations": operations,
                "prepared_total": total, "manifold": manifold, "tick_ns": tick_ns,
                "profile_revision": profile, "witness": witness}

    def gap(reason, message, index, channel, **details):
        return result("UNKNOWN", reason, message,
                      {"location": f"/events/{index}", "channel": channel, **details})

    if (profile, tick_ns) != (revision, cal_period):
        return result("UNKNOWN", "CALIBRATION_BINDING",
                      "轨迹与标定的配置版本或时基不一致",
                      {"location": "/profile_revision", "profile": profile,
                       "calibration": revision, "tick_ns": tick_ns, "calibration_tick_ns": cal_period})
    seconds_per_tick = Fraction(tick_ns, 10**9)
    last_tick = epoch
    active = None
    words = {label: {} for label in channels}
    ref_origins = {label: (epoch, ref["origin"], None) for label, ref in references.items()}
    written = set()
    for index, row in enumerate(events):
        loc = f"/events/{index}"
        event = _object(row, "tick channel kind value", loc)
        tick = _int(event["tick"], f"{loc}/tick", last_tick)
        if tick != last_tick:
            written.clear()
        last_tick = tick
        channel = _name(event["channel"], f"{loc}/channel")
        kind = event["kind"]
        value = event["value"]
        if kind == "wait":
            if value is not None:
                raise ValueError(f"{loc} 的 WAIT 仅接受未知时长 null")
            return gap("WAIT_UNRESOLVED", "缺少 WAIT 的实际时间，参考与作用窗不可重建",
                       index, channel, tick=tick)
        if not isinstance(kind, str) or kind not in {"reference_reset", "gate", "amplitude_word", "phase_word"}:
            raise ValueError(f"{loc}/kind 未定义")
        key = channel, kind
        if key in written:
            return gap("SIMULTANEOUS_WRITES", "同刻重复设置缺少硬件生效顺序", index, channel, tick=tick)
        written.add(key)
        if kind == "reference_reset":
            if channel not in references:
                return gap("REFERENCE_UNKNOWN", "缺少参考通道标定", index, channel, tick=tick)
            if active and active.get("reference_id") == channel:
                return gap("RESET_DURING_GATE", "门内参考复位超出矩形控制模型",
                           index, channel, start=active["source"]["start"], tick=tick)
            ref_origins[channel] = tick, _rat(value, f"{loc}/value"), loc
            continue
        if channel not in channels:
            return gap("CHANNEL_UNBOUND", "事件通道缺少独立物理绑定", index, channel, tick=tick)
        config = channels[channel]
        operation = config["id"]
        if kind in {"amplitude_word", "phase_word"}:
            if operation == "CLEAR":
                raise ValueError(f"{loc} 的 CLEAR 不接受驱动字")
            if active and active["channel"] == channel:
                return gap("WORD_CHANGED_DURING_GATE", "门内驱动字改变超出矩形控制模型",
                           index, channel, start=active["source"]["start"], tick=tick)
            amplitude = kind == "amplitude_word"
            raw = _int(value, f"{loc}/value", -2**31 if amplitude else 0,
                       2**31-1 if amplitude else config["modulus"]-1)
            words[channel][kind] = raw, tick, loc
            continue
        if type(value) is not bool:
            raise ValueError(f"{loc}/value 的 gate 值需为布尔")
        if not value:
            if active is None or active["channel"] != channel:
                return gap("FALL_WITHOUT_RISE", "关闭沿缺少可配对的开启沿", index, channel, tick=tick)
            start = active["start_tick"]
            if tick <= start:
                raise ValueError(f"{loc} 的作用窗需有正长度")
            if not valid[0] <= start < tick <= valid[1]:
                return gap("CALIBRATION_WINDOW", "完整作用窗未落在校准有效期内", index,
                           channel, window=[start, tick], valid_ticks=list(valid))
            active["end_tick"] = tick
            active["source"]["end"] = loc
            if operation != "CLEAR":
                angle = active.pop("rate") * (tick - start) * seconds_per_tick
                field = "exchange_action_rad" if operation == "SM" else "angle_turns"
                active[field] = str(angle)
            operations.append(active)
            active = None
            continue
        if active is not None:
            return gap("OVERLAP_UNSUPPORTED", "作用窗重叠，缺少经核验的同时生成元模型",
                       index, channel, prior=active["id"], current=operation, tick=tick,
                       prior_location=active["source"]["start"])
        active = {"id": operation, "modes": list(config["modes"]), "channel": channel,
                  "start_tick": tick, "source": {"start": loc, "mapping": f"/channels/{channel}"}}
        if operation == "CLEAR":
            continue
        register = words[channel]
        if set(register) != {"amplitude_word", "phase_word"}:
            return gap("WORD_MISSING", "开启沿缺少先前写入的幅度字或相位字",
                       index, channel, tick=tick)
        amp, amp_tick, amp_loc = register["amplitude_word"]
        phase, phase_tick, phase_loc = register["phase_word"]
        if tick - max(amp_tick, phase_tick) < config["setup"]:
            return gap("REGISTER_SETUP", "驱动字在门开始前未满足标定建立时间",
                       index, channel, tick=tick, setup_ticks=config["setup"])
        ref_id = config["reference"]
        ref = references.get(ref_id)
        if ref is None or ref["mode"] is None or ref["drift"] is None:
            return gap("PHASE_REFERENCE_MISSING", "无法确定相位参考与漂移",
                       index, channel, tick=tick, reference=ref_id)
        if ref["mode"] == "continuous" and ref["drift"]:
            return gap("CONTINUOUS_DRIVE_UNSUPPORTED", "门内非零连续相位漂移需时间相关传播",
                       index, channel, tick=tick, reference=ref_id)
        ref_tick, origin, reset_loc = ref_origins[ref_id]
        drift = ref["drift"] * (tick - ref_tick) * seconds_per_tick
        programmed = Fraction(config["sign"] * phase, config["modulus"])
        active.update(rate=config["gain"] * amp, reference_id=ref_id,
                      phase_turns=str((programmed + origin + drift) % 1),
                      phase_terms={"programmed_turns": str(programmed), "origin_turns": str(origin),
                                   "drift_turns": str(drift), "reference_tick": ref_tick})
        active["source"].update(amplitude=amp_loc, phase=phase_loc, reset=reset_loc)

    if active:
        return gap("OPEN_GATE", "事件表结束时仍有开启的作用窗", len(events)-1, active["channel"],
                   start=active["source"]["start"])
    if not operations:
        return result("UNKNOWN", "NO_COMPLETE_OPERATIONS", "轨迹没有可重建的完整作用窗")
    return result("PASS", "TRACE_RECONSTRUCTED", "依据独立通道标定重建了时间、角度和相位")
