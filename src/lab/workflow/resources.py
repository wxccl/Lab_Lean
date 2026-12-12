"""Replay a concrete resource schedule on a common, integer tick axis."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import re

from lab.contract import valid_int


MAX_TASKS = 4096
MAX_BOOKINGS = 16384


@dataclass(frozen=True)
class Resource:
    kind: str
    capacity: Fraction | None
    recovery: int | None
    identity: tuple[str, ...]


@dataclass(frozen=True)
class Booking:
    task: str
    location: str
    start: int
    end: int
    release: int
    amount: Fraction | None
    mode: str | None


def _members(value, required, allowed, loc):
    if not isinstance(value, dict) or not required <= value.keys() <= allowed:
        raise ValueError(f"{loc} 字段无效")


def _name(value):
    return isinstance(value, str) and bool(value.strip()) and len(value) <= 256


def _tick(value, loc):
    if not valid_int(value) or value < 0:
        raise ValueError(f"{loc} 应为非负整数 tick")
    return value


def _quantity(value, loc, integer=False):
    if type(value) is int and valid_int(value):
        result = Fraction(value)
    elif not integer and isinstance(value, str) and re.fullmatch(
        r"[0-9]{1,18}(?:\.[0-9]{1,18}|/[1-9][0-9]{0,17})?", value
    ):
        result = Fraction(value)
    else:
        raise ValueError(f"{loc} 应为精确正数")
    if result <= 0:
        raise ValueError(f"{loc} 应为精确正数")
    return result


def _outcome(status, reason, message, location, **details):
    return dict(status=status, reason=reason, message=message, location=location, details=details)


def _resource_table(definitions, profile):
    if not isinstance(definitions, dict) or len(definitions) > MAX_TASKS:
        raise ValueError("/resources 资源清单无效或超出限制")
    profile = profile or {}
    ports = {
        name: (item["device"].casefold(), re.sub(r"\d+", lambda m: str(int(m.group())), port))
        for item in profile.get("ni", [])
        for interface in ("analog", "digital")
        for name, port in item.get(interface, {}).items()
    }
    clock_ids = {entry["id"] for entry in profile.get("clocks", [])}
    table, assigned, absent = {}, {}, {}
    for name, row in definitions.items():
        if not _name(name):
            raise ValueError("/resources 资源 ID 无效")
        loc = f"/resources/{name}"
        fields = {"kind", "capacity", "recovery_ticks", "channel", "clock_id"}
        _members(row, {"kind"}, fields, loc)
        kind = row["kind"]
        if kind not in ("device", "port", "clock", "power"):
            raise ValueError(f"{loc}/kind 超出支持范围")
        identity = (kind, name)
        if "channel" in row:
            channel = row["channel"]
            if kind != "port" or not _name(channel):
                raise ValueError(f"{loc}/channel 必须引用 NI 逻辑端口")
            if channel in ports:
                identity = ("physical_port", *ports[channel])
            else:
                absent[name] = "Suite profile 未绑定逻辑端口 " + channel
        if "clock_id" in row:
            clock = row["clock_id"]
            if kind != "clock" or not _name(clock):
                raise ValueError(f"{loc}/clock_id 必须引用 Suite 时钟")
            if clock in clock_ids:
                identity = ("physical_clock", clock)
            else:
                absent[name] = "Suite profile 未绑定时钟 " + clock

        capacity = row.get("capacity")
        if kind == "port" and capacity is None:
            capacity = Fraction(1)
        elif capacity is not None:
            capacity = _quantity(capacity, f"{loc}/capacity", integer=kind != "power")
            if (kind == "port" and capacity != 1) or kind == "clock":
                raise ValueError(f"{loc}/capacity 与资源类型不相容")
        recovery = row.get("recovery_ticks")
        if recovery is not None:
            recovery = _tick(recovery, f"{loc}/recovery_ticks")
        resource = Resource(kind, capacity, recovery, identity)
        if identity in assigned and assigned[identity] != resource:
            raise ValueError(f"{loc} 中同一物理资源的容量或恢复参数冲突")
        assigned[identity] = resource
        table[name] = resource
    return table, absent


def _task_table(rows):
    if not isinstance(rows, list) or len(rows) > MAX_TASKS:
        raise ValueError("/tasks 任务清单无效或超出限制")
    tasks, count = {}, 0
    for index, task in enumerate(rows):
        loc = f"/tasks/{index}"
        _members(task, {"id", "start", "end", "uses"}, {"id", "start", "end", "uses", "after"}, loc)
        task_id = task["id"]
        if not _name(task_id) or task_id in tasks:
            raise ValueError(f"{loc}/id 无效或重复")
        start, end = (_tick(task[key], f"{loc}/{key}") for key in ("start", "end"))
        if start >= end:
            raise ValueError(f"{loc} 任务区间应有正时长")
        if not isinstance(task["uses"], list):
            raise ValueError(f"{loc}/uses 应为数组")
        count += len(task["uses"])
        if count > MAX_BOOKINGS:
            raise ValueError("/tasks 下的资源预约超出上限")
        after = task.get("after", [])
        if not isinstance(after, list) or not all(_name(name) for name in after) or len(set(after)) != len(after):
            raise ValueError(f"{loc}/after 应为无重复的任务 ID 数组")
        tasks[task_id] = (start, end, task, loc)
    return tasks


def _bookings(tasks, resources, absent, gaps):
    groups = defaultdict(list)
    by_identity = {}
    for task_id, (start, end, data, loc) in tasks.items():
        used = set()
        for index, use in enumerate(data["uses"]):
            at = f"{loc}/uses/{index}"
            _members(use, {"resource"}, {"resource", "amount", "mode"}, at)
            resource_id = use["resource"]
            if not _name(resource_id) or resource_id in used:
                raise ValueError(f"{at}/resource 资源 ID 无效或重复")
            used.add(resource_id)
            resource = resources.get(resource_id)
            if resource is None or resource_id in absent:
                gaps.append((start, _outcome("UNKNOWN", "RESOURCE_UNBOUND",
                    absent.get(resource_id, "缺少资源配置"), at, resource=resource_id, tasks=[task_id])))
                continue

            issues = []
            capacity = resource.capacity
            recovery = resource.recovery
            if resource.kind != "clock" and capacity is None:
                issues.append(("CAPACITY_UNKNOWN", "缺少资源容量", "capacity"))
            if recovery is None:
                issues.append(("RECOVERY_UNKNOWN", "缺少资源恢复时间", "recovery_ticks"))
            amount, mode = None, None
            if resource.kind == "clock":
                if "amount" in use:
                    raise ValueError(f"{at}/amount 不适用于共享时钟")
                mode = use.get("mode")
                if mode is None:
                    issues.append(("CLOCK_MODE_UNKNOWN", "缺少确定的时钟模式", None))
                elif not _name(mode):
                    raise ValueError(f"{at}/mode 时钟模式无效")
            else:
                if "mode" in use:
                    raise ValueError(f"{at}/mode 仅用于时钟")
                amount = use.get("amount", 1 if resource.kind in ("device", "port") else None)
                if amount is None:
                    issues.append(("AMOUNT_UNKNOWN", "缺少用量", None))
                else:
                    amount = _quantity(amount, f"{at}/amount", integer=resource.kind != "power")
            for reason, message, field in issues:
                groups_loc = f"/resources/{resource_id}/{field}" if field else at
                gaps.append((start, _outcome("UNKNOWN", reason, message, groups_loc,
                                             resource=resource_id, tasks=[task_id])))
            # End is still a lower bound on release if cooldown evidence is absent.
            groups[resource.identity].append(Booking(task_id, at, start, end, end + (recovery or 0), amount, mode))
            by_identity.setdefault(resource.identity, (resource_id, resource))
    return groups, by_identity


def _conflict(resource_id, resource, bookings):
    edges = defaultdict(list)
    for index, booking in enumerate(bookings):
        edges[booking.start].append((True, index))
        edges[booking.release].append((False, index))
    times = sorted(edges)
    active = set()
    aggregate = Fraction(0)
    modes = defaultdict(int)
    for position, now in enumerate(times):
        for entering, index in sorted(edges[now]):
            booking = bookings[index]
            weight = booking.amount or 0
            if entering:
                active.add(index)
                aggregate += weight
                if booking.mode is not None:
                    modes[booking.mode] += 1
            else:
                active.remove(index)
                aggregate -= weight
                if booking.mode is not None:
                    modes[booking.mode] -= 1
                    if not modes[booking.mode]:
                        del modes[booking.mode]
        if resource.kind == "clock":
            if len(modes) <= 1:
                continue
            reason, message = "CLOCK_MODE_CONFLICT", "同一时钟的并行预约要求互不兼容的模式"
            detail = {"modes": sorted(modes)}
        elif resource.capacity is not None and aggregate > resource.capacity:
            reason, message = "CAPACITY_EXCEEDED", "具体并行排程超过资源容量"
            detail = {"capacity": str(resource.capacity), "requested": str(aggregate)}
        else:
            continue
        involved = sorted((bookings[i] for i in active), key=lambda booking: (booking.task, booking.location))
        onset = next(item for item in involved if item.start == now)
        return now, _outcome(
            "FAIL", reason, message, onset.location, **detail,
            resource=resource_id, interval=[now, times[position+1]],
            physical_resource=list(resource.identity), first_task=onset.task,
            tasks=[item.task for item in involved],
            bookings=[{"task": item.task, "location": item.location, "start": item.start,
                       "end": item.end, "release": item.release, "mode": item.mode,
                       "amount": str(item.amount) if item.amount is not None else None}
                      for item in involved],
        )
    return None


def check_schedule(spec, suite_profile=None):
    """Check the supplied replay. A rejected witness leaves other possible schedules open."""
    _members(spec, {"resources", "tasks"}, {"resources", "tasks", "budget_ticks"}, "/schedule")
    resources, absent = _resource_table(spec["resources"], suite_profile)
    tasks = _task_table(spec["tasks"])
    gaps, errors = [], []
    groups, by_identity = _bookings(tasks, resources, absent, gaps)
    finish = max((end for _, end, _, _ in tasks.values()), default=0)
    release = max((b.release for group in groups.values() for b in group), default=finish)
    for task_id, (start, _, task, loc) in tasks.items():
        for upstream_id in task.get("after", []):
            upstream = tasks.get(upstream_id)
            if upstream is None:
                raise ValueError(f"{loc}/after 引用未声明的任务 {upstream_id}")
            if start < upstream[1]:
                errors.append((start, _outcome("FAIL", "PRECEDENCE_VIOLATION",
                    "任务在其前置任务完成前开始", f"{loc}/after",
                    tasks=[upstream_id, task_id], interval=[start, upstream[1]])))
    for identity, bookings in groups.items():
        result = _conflict(*by_identity[identity], bookings)
        if result:
            errors.append(result)

    covered = max(finish, release)
    if "budget_ticks" in spec:
        limit = _tick(spec["budget_ticks"], "/budget_ticks")
        if covered > limit:
            errors.append((limit, _outcome("FAIL", "BUDGET_EXCEEDED",
                "预约完成或资源释放超过给定时长预算", "/budget_ticks",
                interval=[limit, covered], budget_ticks=limit)))
    metrics = {"task_count": len(tasks), "finish_tick": finish,
               "resource_release_min_tick": release}
    if errors or gaps:
        result = min(errors or gaps, key=lambda item: (item[0], item[1]["location"], item[1]["reason"]))[1]
        result["details"].update(metrics)
        return result
    return _outcome("PASS", "WITNESS_REPLAYED", "已重放具体排程的容量、模式、恢复和先后约束",
                    "/tasks", **metrics)
