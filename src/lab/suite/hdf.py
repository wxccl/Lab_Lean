"""Bounded, read-only labscript HDF5 inspection.

Native paths follow labscript's save_labscripts/generate_connection_table
and Runmanager's make_single_run_file. No Python or serialized device
objects from a shot are executed.
"""

from hashlib import sha256
import io
import json
import math
from pathlib import Path
import re
import tokenize

import h5py
import numpy as np


MAX_NODES = 2048
MAX_DEPTH = 16
MAX_SCRIPT_BYTES = 4 * 1024 * 1024
MAX_FILE_BYTES = 256 * 1024 * 1024
MAX_READ_BYTES = 32 * 1024 * 1024
MAX_ITEMS = 2_000_000
MAX_METADATA_TEXT = 256 * 1024
SAFE_FILTERS = {1, 2, 3}  # built-in DEFLATE, shuffle and Fletcher32
PROPERTY_HEADER = "Content-Type: application/json "


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode("utf-8")


def _semantic_property(value):
    """Normalize labscript_utils tagged JSON properties without activating any types."""
    if not isinstance(value, str) or not value.startswith(PROPERTY_HEADER):
        return value

    def unique(pairs):
        result = {}
        for key, item in pairs:
            if key in result:
                raise ValueError("HDF5 JSON 属性包含重复字段")
            result[key] = item
        return result

    def non_finite(_constant):
        raise ValueError("HDF5 JSON 属性包含非有限数")

    try:
        content = json.loads(value[len(PROPERTY_HEADER):], object_pairs_hook=unique,
                             parse_constant=non_finite)
        return PROPERTY_HEADER + canonical(content).decode("utf-8")
    except (ValueError, RecursionError) as exc:
        raise ValueError("HDF5 文档内的 Labscript JSON 属性无效") from exc


def record(id, reason, message, location=None):
    row = {"id": id, "reason": reason, "message": message}
    if location is not None:
        row["location"] = location
    return row


def source_digest(path):
    """Use compiler-style decoding and universal newlines while keeping source text exact."""
    with path.open("rb") as handle:
        raw = handle.read(MAX_SCRIPT_BYTES + 1)
    if len(raw) > MAX_SCRIPT_BYTES:
        raise ValueError("源码快照超出大小上限")
    encoding, _ = tokenize.detect_encoding(io.BytesIO(raw).readline)
    text = raw.decode(encoding)
    return _script_sha(text)


def _script_sha(text):
    return sha256(text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")).hexdigest()


def _plain(value, *, text_limit=MAX_METADATA_TEXT):
    """Only decompose simple HDF5 values. Never dereference object references."""
    if isinstance(value, h5py.Reference):
        if not value and not isinstance(value, h5py.RegionReference):
            return None  # Runmanager's representation of None
        raise ValueError("禁止 HDF5 对象或区域引用")
    if isinstance(value, bytes):
        if len(value) > text_limit:
            raise ValueError("HDF5 文本超出大小上限")
        return value.decode("utf-8")
    if isinstance(value, str):
        if len(value.encode("utf-8")) > text_limit:
            raise ValueError("HDF5 文本超出大小上限")
        return value
    if isinstance(value, np.void):
        if not value.dtype.names:
            raise ValueError("未知的二进制字段")
        return {key: _plain(value[key]) for key in value.dtype.names}
    if isinstance(value, np.ndarray):
        return [_plain(item) for item in value] if value.ndim else _plain(value[()])
    if isinstance(value, np.generic):
        v = value.item()
        if isinstance(v, np.generic):
            raise ValueError("此 HDF5 标量精度暂不支持")
        return _plain(v)
    if value is None or type(value) in {bool, int}:
        return value
    if type(value) is float and math.isfinite(value):
        return value
    raise ValueError("HDF5 含不支持的值类型或非有限数")


def _check_dtype(dtype, *, allow_ref=False):
    if dtype.names is not None:
        for name in dtype.names:
            _check_dtype(dtype[name], allow_ref=allow_ref)
    elif dtype.subdtype is not None:
        _check_dtype(dtype.subdtype[0], allow_ref=allow_ref)
    elif h5py.check_dtype(ref=dtype) is not None:
        if not allow_ref:
            raise ValueError("禁止数据集内 HDF5 引用")
    elif dtype.kind == "O":
        if h5py.check_string_dtype(dtype) is None:
            raise ValueError("禁止可变长非文本值")
    elif dtype.kind not in "biufS":
        raise ValueError("未知 HDF5 数据类型")


class SafeHDF:
    def __init__(self, handle):
        self.handle = handle
        self.bytes_read = 0

    def _budget(self, length):
        self.bytes_read += length
        if self.bytes_read > MAX_READ_BYTES:
            raise ValueError("HDF5 读取超出预算")

    def get(self, path):
        parts = path.split("/")[1:]
        if not path.startswith("/") or len(parts) > MAX_DEPTH or any(
                not name or name in {".", ".."} or len(name) > 256 for name in parts):
            raise ValueError("HDF5 路径无效")
        current = self.handle
        for element in parts:
            if not isinstance(current, h5py.Group):
                return None
            link = current.get(element, getlink=True)
            if link is None:
                return None
            if not isinstance(link, h5py.HardLink):
                raise ValueError("禁止 HDF5 软链接或外部链接")
            current = current[element]
        return current

    def attrs(self, owner, *, allow_ref=False):
        if len(owner.attrs) > MAX_NODES:
            raise ValueError("HDF5 属性过多")
        result = {}
        for key in owner.attrs:
            attr = owner.attrs.get_id(key)
            size = attr.get_storage_size()
            if size > MAX_METADATA_TEXT or math.prod(attr.shape) > MAX_NODES:
                raise ValueError("HDF5 属性超出大小上限")
            _check_dtype(attr.dtype, allow_ref=allow_ref)
            value = _plain(owner.attrs[key])
            self._budget(max(size, len(canonical(value))))
            result[key] = value
        return result

    def read(self, dataset):
        if not isinstance(dataset, h5py.Dataset) or dataset.shape is None:
            raise ValueError("需要受支持的 HDF5 数据集")
        if dataset.is_virtual or dataset.external:
            raise ValueError("禁止 HDF5 虚拟或外置数据集")
        dcpl = dataset.id.get_create_plist()
        for index in range(dcpl.get_nfilters()):
            if dcpl.get_filter(index)[0] not in SAFE_FILTERS:
                raise ValueError("HDF5 数据集使用了未经允许的过滤器")
        _check_dtype(dataset.dtype)
        if dataset.size > MAX_ITEMS:
            raise ValueError("HDF5 数据集元素过多")
        # Native script and connection table contain VLEN UTF-8 text.
        if dataset.dtype.hasobject and dataset.size > MAX_NODES:
            raise ValueError("HDF5 可变长数据集行数超出上限")
        self._budget(dataset.size * dataset.dtype.itemsize)
        value = dataset[()]
        if dataset.dtype.hasobject:
            limit = MAX_SCRIPT_BYTES if dataset.name == "/script" else MAX_METADATA_TEXT
            self._budget(len(canonical(_plain(value, text_limit=limit))))
        return value


def connection_digest(rows, master=None):
    if not isinstance(rows, np.ndarray) or rows.ndim != 1 or not rows.size:
        raise ValueError("需要非空一维连接表")
    fields = rows.dtype.names or ()
    required = {"name", "class", "parent", "parent port"}
    if not required.issubset(fields):
        raise ValueError("连接表缺少设备、类、父设备或端口字段")
    records = [_plain(row) for row in rows]
    devices = {}
    ports = set()
    for row in records:
        for key in ("unit conversion params", "properties"):
            if key in row:
                row[key] = _semantic_property(row[key])
        name, cls, parent, port = [row[key] for key in ("name", "class", "parent", "parent port")]
        if not all(isinstance(x, str) and x for x in (name, cls, parent, port)):
            raise ValueError("连接表设备字段无效")
        if name in devices:
            raise ValueError("连接表重复设备名")
        # Multiple devices may share one ClockLine via the native "internal"
        # parent port. Enforce uniqueness only of declared physical NI lines.
        if parent != "None" and re.fullmatch(r"port[0-9]+/line[0-9]+|ao[0-9]+|ai[0-9]+", port):
            if (parent, port) in ports:
                raise ValueError("连接表重复父设备端口")
            ports.add((parent, port))
        devices[name] = parent
    if master not in {None, "None"} and master not in devices:
        raise ValueError("连接表的主时钟缺少设备记录")
    for parent in devices.values():
        if parent != "None" and parent not in devices:
            raise ValueError("连接表缺少父设备")
    for device in devices:
        seen = set()
        cursor = device
        while cursor != "None":
            if cursor in seen:
                raise ValueError("连接表存在循环")
            seen.add(cursor)
            cursor = devices[cursor]
    return sha256(canonical({"rows": sorted(records, key=lambda x: x["name"]),
                             "master": master})).hexdigest()


def _layer(reader, names, tables, requested):
    digest = sha256()
    visited = set()
    count = 0
    datasets = 0

    def walk(path, owner, depth):
        nonlocal count, datasets
        count += 1
        if count > MAX_NODES or depth > MAX_DEPTH:
            raise ValueError("HDF5 层级超出读取上限")
        address = h5py.h5o.get_info(owner.id).addr
        if address in visited:
            raise ValueError("HDF5 层级存在环或重复硬链接")
        visited.add(address)
        attrs = {key: _semantic_property(value) for key, value in reader.attrs(owner).items()}
        digest.update(canonical([path, attrs]))
        if isinstance(owner, h5py.Group):
            if len(owner) > MAX_NODES:
                raise ValueError("HDF5 组项数超过限制")
            for child in sorted(owner):
                sub = path + "/" + child
                walk(sub, reader.get(sub), depth + 1)
        else:
            data = reader.read(owner)
            datasets += bool(owner.size)
            if owner.dtype.hasobject:
                digest.update(canonical([owner.shape, _plain(data)]))
            else:
                digest.update(canonical([owner.shape, owner.dtype.descr]))
                if owner.dtype.names:
                    # Normalize structured contents without padding bytes.
                    for name in owner.dtype.names:
                        digest.update(np.ascontiguousarray(np.asarray(data)[name]).tobytes())
                else:
                    digest.update(np.ascontiguousarray(data).tobytes())
            if path in requested:
                tables[path] = np.array(data, copy=True)

    for path in sorted(names):
        owner = reader.get(path)
        if owner is not None:
            walk(path, owner, 0)
    return (digest.hexdigest() if count else None), datasets


def inspect_h5(path, dataset_paths=()):
    """Inspect one explicitly chosen local HDF5 snapshot. Return safe copied arrays only."""
    path = Path(path)
    result = {"kind": "unknown", "globals": None, "tables": {}, "gaps": [],
              "compiled_sha256": None, "plugin_versions": {}}
    try:
        before = path.stat()
        if not path.is_file() or before.st_size > MAX_FILE_BYTES:
            raise ValueError("HDF5 文件超过 256 MiB 上限或不是普通文件")
        requested = set(dataset_paths)
        if len(requested) > MAX_NODES or any(not path.startswith(("/devices/", "/waits"))
                                            for path in requested):
            raise ValueError("请求的数据集路径超出编译载荷范围")
        with h5py.File(path, "r") as handle:
            if len(handle) > MAX_NODES:
                raise ValueError("HDF5 顶层节点过多")
            reader = SafeHDF(handle)
            # Classify unrecognized top-level paths without following any links.
            names = sorted(handle)
            if any(not isinstance(handle.get(name, getlink=True), h5py.HardLink) for name in names):
                raise ValueError("禁止 HDF5 顶层软链接或外部链接")
            result["top_level"] = names
            version_keys = {"labscript": "labscript_version", "labscript_devices": "labscript_devices_version"}
            for key, attr in version_keys.items():
                if attr in handle.attrs:
                    version = handle.attrs.get_id(attr)
                    if version.shape != () or version.get_storage_size() > 1024:
                        raise ValueError("版本属性不是短标量")
                    _check_dtype(version.dtype)
                    value = _plain(handle.attrs[attr], text_limit=512)
                    if isinstance(value, str) and value:
                        result["plugin_versions"][key] = value
            g = reader.get("/globals")
            if g is not None and not isinstance(g, h5py.Group):
                raise ValueError("HDF5 /globals 应当是一个组")
            if g is not None:
                values = reader.attrs(g, allow_ref=True)
                if values or any(k in handle.attrs for k in ("run number", "n_runs", "sequence_id")):
                    result["globals"] = values
                if len(g) > MAX_NODES:
                    raise ValueError("HDF5 参数分组过多")
                groups = {}
                for name in sorted(g):
                    group = reader.get("/globals/" + name)
                    if not isinstance(group, h5py.Group) or len(group.attrs) > MAX_NODES:
                        raise ValueError("HDF5 参数配方分组结构无效")
                    groups[name] = len(group.attrs)
                    # Ensure these known links are safe. Report counts only, never evaluate recipes.
                    for child in ("units", "expansion"):
                        metadata = reader.get("/globals/" + name + "/" + child)
                        if metadata is not None and not isinstance(metadata, h5py.Group):
                            raise ValueError("HDF5 参数配方元数据分组无效")
                result["globals_recipe_groups"] = groups
            script = reader.get("/script")
            if script is not None:
                if not isinstance(script, h5py.Dataset) or script.shape != ():
                    raise ValueError("编译源码应当是单个文本值")
                text = _plain(reader.read(script), text_limit=MAX_SCRIPT_BYTES)
                if not isinstance(text, str) or not text.strip():
                    raise ValueError("嵌入源码为空")
                result["script_sha256"] = _script_sha(text)
            table = None
            try:
                table = reader.get("/connection table")
                if table is not None:
                    attrs = reader.attrs(table)
                    rows = reader.read(table)
                    master = attrs.get("master_pseudoclock")
                    result["connection_sha256"] = connection_digest(rows, master)
                    result["master_pseudoclock"] = master
                    result["connection_rows"] = sorted(
                        [{key: _plain(row[key]) for key in ("name", "class", "parent", "parent port")}
                         for row in rows], key=lambda item: item["name"])
            except (ValueError, OSError, UnicodeError, KeyError, TypeError, RuntimeError) as exc:
                message = str(exc) if type(exc) is ValueError else "不能安全读取连接表"
                result["gaps"].append(record("H5-CONNECTION", "UNREADABLE_CONNECTION",
                                             message, "/connection table"))
            devices = reader.get("/devices")
            if devices is not None and not isinstance(devices, h5py.Group):
                raise ValueError("HDF5 /devices 应当是一个组")
            compiled, device_data = _layer(reader, ["/devices"], result["tables"], requested)
            if device_data:
                compiler_tables, _ = _layer(reader, ["/waits", "/shot_properties", "/calibrations"],
                                            result["tables"], requested)
                result["compiled_sha256"] = sha256(canonical([compiled, compiler_tables,
                                                              result.get("connection_sha256")])).hexdigest()
                result["kind"] = "compiled"
                result["prawn_properties"] = {}
                for row in result.get("connection_rows", []):
                    if row["class"] != "PrawnBlaster" or "/" in row["name"]:
                        continue
                    owner = reader.get("/devices/" + row["name"])
                    if owner is not None:
                        props = reader.attrs(owner)
                        result["prawn_properties"][row["name"]] = {
                            key: _semantic_property(props[key]) for key in (
                                "clock_frequency", "is_master_pseudoclock", "external_clock_pin",
                                "max_instructions") if key in props
                        }
            elif g is not None and names == ["globals"]:
                result["kind"] = "globals_only"
            elif table is not None and script is None:
                result["kind"] = "connection_table"
            elif g is not None or script is not None:
                result["kind"] = "uncompiled"
            result["append_layers"] = [name for name in ("data", "images", "results") if name in names]
        with path.open("rb") as raw:
            archive = sha256()
            archived = 0
            for data in iter(lambda: raw.read(1024 * 1024), b""):
                archived += len(data)
                if archived > before.st_size:
                    raise ValueError("检查期间 HDF5 文件继续增长")
                archive.update(data)
        after = path.stat()
        if (before.st_size, before.st_mtime_ns, before.st_ino) != (
                after.st_size, after.st_mtime_ns, after.st_ino):
            raise ValueError("检查期间 HDF5 文件发生变化")
        result["archive_sha256"] = archive.hexdigest()
    except (ValueError, OSError, UnicodeError, KeyError, TypeError, RuntimeError) as exc:
        result.update(kind="unreadable", tables={}, compiled_sha256=None)
        message = str(exc) if type(exc) is ValueError else "HDF5 文件或内部数据无法安全读取"
        result["gaps"].append(record("H5-OPEN", "UNREADABLE", message))
    return result
