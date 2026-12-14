"""Strict project interchange and path validation for the first release."""
import hashlib
import json
import re
from pathlib import Path, PurePosixPath

SCHEMA_VERSION = 1
PROFILE = "rabi-square-v1"
POLICY = "rabi-square-v1.0"
MAX_JSON = 2 * 1024 * 1024
MAX_SOURCES = 128


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"JSON 含重复字段 {key}")
        result[key] = value
    return result


def _nonfinite(value):
    raise ValueError(f"JSON 含非有限值 {value}")


def read_json(path):
    if path.is_symlink():
        raise ValueError("JSON 文件不能是符号链接")
    with path.open("rb") as stream:
        data = stream.read(MAX_JSON + 1)
    return decode_json(data, path.name)


def decode_json(data, name):
    if len(data) > MAX_JSON:
        raise ValueError("JSON 文件超过读取上限")
    try:
        return json.loads(data.decode("utf-8-sig"), object_pairs_hook=_unique,
                          parse_constant=_nonfinite)
    except (RecursionError, UnicodeDecodeError) as exc:
        raise ValueError("JSON 编码或嵌套无效") from exc
    except ValueError as exc:
        raise ValueError(f"{name}: {exc}") from exc


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False)
                    + "\n", encoding="utf-8")


def project_digest(project):
    encoded = json.dumps(project, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def make_lock(project):
    return {
        "schema_version": SCHEMA_VERSION,
        "profile": PROFILE,
        "policy": POLICY,
        "sources": {item["id"]: item["sha256"] for item in project["sources"]},
        "project_sha256": project_digest(project),
    }


def _members(obj, required, field):
    if not isinstance(obj, dict):
        raise ValueError(f"{field} 需要对象")
    keys = set(required.split())
    if set(obj) != keys:
        raise ValueError(f"{field} 缺少 {sorted(keys - obj.keys())}，多出 {sorted(obj.keys() - keys)}")


def valid_int(value):
    return type(value) is int and abs(value) <= 10**15


def valid_digest(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value)


def _text(value, max_length=500):
    return isinstance(value, str) and bool(value) and len(value) <= max_length


def _location(loc, sources):
    if (not isinstance(loc, dict) or not isinstance(loc.get("source_id"), str)
            or loc["source_id"] not in sources):
        raise ValueError("位置必须引用清单内的来源")
    numbers = [v for k, v in loc.items() if k in {"line", "page", "column"}]
    if (len(set(loc) & {"line", "page"}) != 1 or
        set(loc) - {"line", "page", "source_id", "column"} or
        not all(valid_int(v) and v > 0 for v in numbers)):
        raise ValueError("来源位置必须包含正数页码或行号")


def monitored_source(root, relative):
    if (not isinstance(relative, str) or "\\" in relative or ":" in relative
        or any(ord(c) < 32 for c in relative)):
        raise ValueError("来源路径不是有效的项目相对路径")
    parts = PurePosixPath(relative).parts
    if len(parts) < 2 or parts[0] != "source" or ".." in parts:
        raise ValueError("来源必须位于项目的 source/ 内")
    cursor = root
    for part in parts:
        cursor /= part
        if cursor.is_symlink() or getattr(cursor, "is_junction", lambda: False)():
            raise ValueError("来源路径不能经过链接")
    if cursor.resolve().is_relative_to(root.resolve()):
        return cursor
    raise ValueError("来源路径越界")


def validate_project(root, project):
    _members(project, "schema_version profile sources goal calibration pulse gaps", "project.json")
    if (type(project["schema_version"]) is not int or project["schema_version"] != SCHEMA_VERSION
        or project["profile"] != PROFILE):
        raise ValueError("暂不支持该项目版本或实验配置")
    sources = project["sources"]
    if not isinstance(sources, list) or not 1 <= len(sources) <= MAX_SOURCES:
        raise ValueError("来源清单大小无效")
    source_ids = set()
    paths = set()
    for item in sources:
        _members(item, "id path role sha256", "source")
        sid = item["id"]
        if not isinstance(sid, str) or not re.fullmatch(r"S[0-9]{3,}", sid) or sid in source_ids:
            raise ValueError("来源 ID 无效或重复")
        if item["role"] not in ("goal", "sequence") or not valid_digest(item["sha256"]):
            raise ValueError("来源角色或摘要无效")
        relative = monitored_source(root, item["path"]).relative_to(root).as_posix().casefold()
        if relative in paths:
            raise ValueError("来源路径重复")
        source_ids.add(sid)
        paths.add(relative)
    goal = project["goal"]
    if goal is not None:
        fields = "quantity nominal tolerance model location"
        if isinstance(goal, dict) and "model_location" in goal:
            fields += " model_location"
            _location(goal["model_location"], source_ids)
        _members(goal, fields, "goal")
        if goal["quantity"] != "theta_over_pi" or not _text(goal["model"], 100):
            raise ValueError("目标量或模型无效")
        for key in ("nominal", "tolerance"):
            value = goal[key]
            if not isinstance(value, str) or not re.fullmatch(r"-?[0-9]{1,20}(/[1-9][0-9]{0,19})?", value):
                raise ValueError(f"目标字段 {key} 必须是有理数")
        _location(goal["location"], source_ids)
    cal = project["calibration"]
    if cal is not None:
        _members(cal, "lo hi unit location", "calibration")
        if cal["unit"] != "tick" or not all(valid_int(cal[k]) for k in ("lo", "hi")):
            raise ValueError("标定时间必须使用整数 tick")
        _location(cal["location"], source_ids)
    pulse = project["pulse"]
    if pulse is not None:
        _members(pulse, "channel start end unit on_location off_location", "pulse")
        if (pulse["unit"] != "tick" or not _text(pulse["channel"], 128)
            or not all(valid_int(pulse[k]) for k in ("start", "end"))):
            raise ValueError("请求脉冲时间必须使用整数 tick")
        for key in ("on_location", "off_location"):
            _location(pulse[key], source_ids)
    gaps = project["gaps"]
    if not isinstance(gaps, list) or len(gaps) > 400:
        raise ValueError("缺口列表大小无效")
    for gap in gaps:
        if not isinstance(gap, dict) or not all(_text(gap.get(k), 2000)
                                                for k in ("id", "reason", "message")):
            raise ValueError("缺口记录字段无效")
    return project


def validate_lock(lock):
    _members(lock, "schema_version profile policy sources project_sha256", "lock.json")
    if (type(lock["schema_version"]) is not int or lock["schema_version"] != SCHEMA_VERSION
        or lock["profile"] != PROFILE or lock["policy"] != POLICY
        or not valid_digest(lock["project_sha256"]) or not isinstance(lock["sources"], dict)):
        raise ValueError("项目锁版本、策略或摘要无效")
    if not all(valid_digest(value) for value in lock["sources"].values()):
        raise ValueError("项目锁来源摘要无效")
    return lock
