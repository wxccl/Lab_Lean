"""Independently declared inventory and pairing requirements for Suite evidence."""
from fractions import Fraction
from pathlib import Path
import re

from lab.contract import read_json
from .hdf import PROPERTY_HEADER, canonical, record, source_digest


PROFILE_VERSION = 1
VERSION_KEYS = {"labscript", "labscript_devices"}


def _is_sha(value):
    return isinstance(value, str) and re.fullmatch(r"[a-f0-9]{64}", value) is not None


def _name(value):
    return isinstance(value, str) and bool(value.strip()) and len(value) <= 200


def _integer(value, minimum=1):
    return type(value) is int and minimum <= value <= 10**15


def _version_map(value):
    return isinstance(value, dict) and VERSION_KEYS <= value.keys() and all(
        _name(k) and _name(v) for k, v in value.items())


def read_profile(path):
    """Read a local, independently provided configuration. No default hardware values."""
    data = read_json(Path(path))
    if not isinstance(data, dict) or type(data.get("schema_version")) is not int or data["schema_version"] != PROFILE_VERSION:
        raise ValueError("不支持的 Suite profile 版本")
    if not _integer(data.get("tick_ns")):
        raise ValueError("Suite profile 必须声明正整数 tick_ns")
    if "connection_sha256" in data and not _is_sha(data["connection_sha256"]):
        raise ValueError("Suite profile 的连接表摘要无效")
    if "plugin_versions" in data and not _version_map(data["plugin_versions"]):
        raise ValueError("Suite profile 版本要求必须包含 labscript 和 labscript_devices")
    clocks = data.get("clocks", [])
    if not isinstance(clocks, list) or len(clocks) > 128:
        raise ValueError("Suite profile 时钟表无效")
    clock_ids = set()
    clock_tables = set()
    for clock in clocks:
        if not isinstance(clock, dict) or not _name(clock.get("id")) or not _name(clock.get("dataset")):
            raise ValueError("Suite profile 需要时钟 ID 及数据集")
        if not clock["dataset"].startswith("/devices/") or ".." in clock["dataset"].split("/"):
            raise ValueError("时钟数据集必须位于 /devices/ 下")
        if clock["id"] in clock_ids or clock["dataset"] in clock_tables:
            raise ValueError("Suite profile 时钟映射重复")
        clock_ids.add(clock["id"])
        clock_tables.add(clock["dataset"])
        for key in ("half_cycle_ticks", "minimum_half_period", "max_instructions"):
            if not _integer(clock.get(key)):
                raise ValueError(f"Suite profile 时钟参数 {key} 必须是正整数")
        if not _integer(clock.get("start_tick"), 0):
            raise ValueError("Suite profile start_tick 必须是非负整数")
    devices = data.get("ni", [])
    if not isinstance(devices, list) or len(devices) > 128:
        raise ValueError("Suite profile 的 NI 设备表无效")
    device_ids = set()
    logical_channels = set()
    physical_channels = set()
    for device in devices:
        if (not isinstance(device, dict) or not _name(device.get("device"))
            or not _name(device.get("clock_id")) or device["clock_id"] not in clock_ids):
            raise ValueError("Suite profile 的 NI 设备需关联已声明时钟")
        if device["device"].casefold() in device_ids:
            raise ValueError("Suite profile 含重复 NI 设备名")
        device_ids.add(device["device"].casefold())
        for mode, pattern in (("digital", r"port[0-9]+/line[0-9]+"), ("analog", r"ao[0-9]+")):
            channels = device.get(mode, {})
            if not isinstance(channels, dict) or len(channels) > 512:
                raise ValueError("Suite profile 通道映射无效")
            for logical, name in channels.items():
                if not _name(logical) or not isinstance(name, str) or not re.fullmatch(pattern, name):
                    raise ValueError("Suite profile 通道名无效")
                # Strip leading zero aliases without relying on device naming convention.
                port = re.sub(r"\d+", lambda m: str(int(m.group())), name)
                physical = device["device"].casefold(), port
                if physical in physical_channels or logical in logical_channels:
                    raise ValueError("Suite profile 含重复物理端口或逻辑通道")
                physical_channels.add(physical)
                logical_channels.add(logical)
    for key in ("dds", "camera", "awg"):
        if key in data and not isinstance(data[key], dict):
            raise ValueError(f"Suite profile 的 {key} 必须是对象")
    return data


def pair(source, shot, expected_globals, profile):
    """Return every unbound anchor. Matching establishes consistency with declarations."""
    gaps = list(shot.get("gaps", []))
    if shot.get("kind") != "compiled" or not _is_sha(shot.get("compiled_sha256")):
        gaps.append(record("PAIR-PAYLOAD", "MISSING_COMPILED_PAYLOAD",
                           "未见可核验的设备编译数据集", "/devices"))

    try:
        selected_source = source_digest(Path(source))
    except (OSError, ValueError, SyntaxError):
        selected_source = None
    if selected_source is None or not _is_sha(shot.get("script_sha256")):
        gaps.append(record("PAIR-SCRIPT", "MISSING_SCRIPT",
                           "缺少选定源文件或 HDF5 内嵌源码摘要", "/script"))
    elif selected_source != shot["script_sha256"]:
        gaps.append(record("PAIR-SCRIPT", "SCRIPT_MISMATCH",
                           "HDF5 内的源码与选定脚本不一致", "/script"))

    actual_globals = shot.get("globals")
    if not isinstance(expected_globals, dict) or not isinstance(actual_globals, dict):
        gaps.append(record("PAIR-GLOBALS", "MISSING_EXPANDED_GLOBALS",
                           "缺少独立的预期参数或该 shot 的已展开参数", "/globals"))
    else:
        try:
            matches = canonical(expected_globals) == canonical(actual_globals)
        except (TypeError, ValueError):
            matches = False
        if not matches:
            gaps.append(record("PAIR-GLOBALS", "GLOBALS_MISMATCH",
                               "展开参数值、类型或完整名称集合不一致", "/globals"))

    profile = profile or {}
    required_connection = profile.get("connection_sha256")
    recorded_connection = shot.get("connection_sha256")
    if not _is_sha(required_connection) or not _is_sha(recorded_connection):
        gaps.append(record("PAIR-CONNECTION", "MISSING_CONNECTION",
                           "缺少独立连接表锚点或 shot 内连接表摘要", "/connection table"))
    elif required_connection != recorded_connection:
        gaps.append(record("PAIR-CONNECTION", "CONNECTION_MISMATCH",
                           "连接表逻辑摘要不一致", "/connection table"))

    requested_versions = profile.get("plugin_versions")
    actual_versions = shot.get("plugin_versions")
    if not _version_map(requested_versions) or not _version_map(actual_versions):
        gaps.append(record("PAIR-VERSION", "MISSING_PLUGIN_VERSIONS",
                           "缺少预期或 shot 自身记录的 Labscript 与设备插件版本",
                           "/@labscript_version, /@labscript_devices_version"))
    elif any(key not in actual_versions for key in requested_versions):
        gaps.append(record("PAIR-VERSION", "MISSING_PLUGIN_VERSIONS",
                           "缺少某个已固定插件的 shot 版本证据", "/@labscript_devices_version"))
    elif any(actual_versions[key] != value for key, value in requested_versions.items()):
        gaps.append(record("PAIR-VERSION", "VERSION_MISMATCH",
                           "shot 记录的编译或设备插件版本与目标配置不一致",
                           "/@labscript_version, /@labscript_devices_version"))
    return gaps


def verify_inventory(profile, shot):
    """Bind each configured physical channel and NI clock to the compiled topology."""
    clocks = {item["id"]: item for item in profile.get("clocks", [])}
    rows = {row["name"]: row for row in shot.get("connection_rows", [])}
    gaps = []

    def add(reason, message, name):
        gaps.append(record("PAIR-INVENTORY", reason, message, f"/connection table[{name}]"))

    for ni in profile.get("ni", []):
        name = ni["device"]
        row = rows.get(name, {})
        if row.get("class") not in {"NI_PXIe_6363", "NI_PXIe_6739"}:
            add("NI_CLASS_UNBOUND", "连接表中的 NI 设备不在此解码配置范围内", name)
            continue
        clock = clocks.get(ni["clock_id"], {})
        table = clock.get("dataset", "")
        match = re.fullmatch(r"/devices/([^/]+)/PULSE_PROGRAM_([0-9]+)", table)
        line = rows.get(row.get("parent"), {})
        pseudo = rows.get(line.get("parent"), {})
        board = rows.get(pseudo.get("parent"), {})
        if (not match or row.get("parent port") != "internal" or line.get("class") != "ClockLine"
            or not re.fullmatch(r"GPIO [0-9]+", line.get("parent port", ""))
            or pseudo.get("class") != "_PrawnBlasterPseudoclock"
            or pseudo.get("parent port") != f"pseudoclock {int(match[2])}"
            or board.get("name") != match[1] or board.get("class") != "PrawnBlaster"
            or board.get("name") != shot.get("master_pseudoclock")
            or board.get("parent") != "None"):
            add("CLOCK_LINEAGE_UNBOUND", "NI 父时钟无法对应到所选的主 PrawnBlaster 硬件时钟和载荷表", name)
        else:
            props = shot.get("prawn_properties", {}).get(board["name"], {})
            frequency = props.get("clock_frequency")
            limit = props.get("max_instructions")
            if (type(frequency) not in {int, float} or frequency <= 0 or not _integer(limit)
                or props.get("is_master_pseudoclock") is not True
                or props.get("external_clock_pin") != PROPERTY_HEADER + "null"):
                add("CLOCK_PROPERTIES_UNBOUND", "缺少主时钟的内部频率、模式或指令容量记录", board["name"])
            elif (not _integer(profile.get("tick_ns")) or not _integer(clock.get("half_cycle_ticks"))
                  or Fraction(str(frequency)) * profile["tick_ns"] * clock["half_cycle_ticks"] != 10**9
                  or clock.get("start_tick") != 0
                  or not _integer(clock.get("max_instructions")) or clock["max_instructions"] > limit):
                add("CLOCK_PROPERTIES_MISMATCH", "配置的半周期、起始 tick 或容量与编译时钟属性不符",
                    board["name"])
        for mode, allowed in (("digital", {"DigitalOut", "Shutter", "Trigger"}),
                              ("analog", {"AnalogOut"})):
            for logical, port in ni.get(mode, {}).items():
                output = rows.get(logical, {})
                if (output.get("parent") != name or output.get("parent port") != port
                    or output.get("class") not in allowed):
                    add("CHANNEL_MAP_MISMATCH", "通道类、父板卡或物理端口与连接表不符", logical)
    return gaps
