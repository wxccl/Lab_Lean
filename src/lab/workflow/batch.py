"""Exact finite exploration of declared integer-tick batch paths."""

from collections import defaultdict, deque
from dataclasses import dataclass, replace


MAX_TICK = 10**12
MAX_STATES = 50_000
MAX_PATH_STEPS = 512
PHASES = {"warmup", "stabilize", "calibrate", "validate", "acquire",
          "drift", "done", "abort"}
OUTCOMES = {"ok", "fail", "timeout", "drift"}
TERMINAL = {"done", "abort"}


def _object(value, label):
    if not isinstance(value, dict):
        raise ValueError(f"{label} 必须是对象")
    return value


def _number(value, label, lower=0, upper=MAX_TICK):
    if type(value) is not int or not lower <= value <= upper:
        raise ValueError(f"{label} 必须是 {lower}–{upper} 内的整数")
    return value


def _name(value, label):
    if type(value) is not str or not value.strip() or len(value) > 128:
        raise ValueError(f"{label} 必须是非空名称")
    return value


def _keys(obj, allowed, label):
    if set(obj) - set(allowed.split()):
        raise ValueError(f"{label} 存在未支持字段")


@dataclass(frozen=True)
class State:
    node: str
    tick: int = 0
    attempts: int = 0
    warm: bool = False
    stable: bool = False
    pending: bool = False
    issued: int | None = None
    acquired: bool = False


@dataclass(frozen=True)
class Edge:
    id: str
    source: str
    target: str
    outcome: str
    low: int
    high: int
    attempts_remaining: bool | None


@dataclass(frozen=True)
class Config:
    initial: str
    phases: dict
    edges: dict
    max_attempts: int
    budget: int
    cal_id: str
    revision: str
    life: int


@dataclass(frozen=True)
class Visit:
    state: State
    previous: "Visit | None" = None
    edge: Edge | None = None
    depth: int = 0


def _parse(workflow):
    workflow = _object(workflow, "workflow")
    _keys(workflow, "initial max_attempts budget_ticks calibration states transitions", "workflow")
    initial = _name(workflow.get("initial"), "initial")
    maximum = _number(workflow.get("max_attempts"), "max_attempts", 1, 1000)
    budget = _number(workflow.get("budget_ticks"), "budget_ticks", 1)
    cal = _object(workflow.get("calibration"), "calibration")
    _keys(cal, "id profile_revision valid_for_ticks", "calibration")
    life = _number(cal.get("valid_for_ticks"), "valid_for_ticks", 1)
    revision = _name(cal.get("profile_revision"), "profile_revision")
    cal_id = _name(cal.get("id"), "calibration.id")
    states = _object(workflow.get("states"), "states")
    if not 1 <= len(states) <= 128:
        raise ValueError("states 数量超限")
    phases = {}
    timeouts = {}
    for name, state in states.items():
        _name(name, "state ID")
        state = _object(state, name)
        _keys(state, "phase timeout_ticks", name)
        phase = _name(state.get("phase"), f"{name}.phase")
        if phase not in PHASES:
            raise ValueError(f"{name} 的 phase 未定义")
        if phase not in TERMINAL:
            timeouts[name] = _number(state.get("timeout_ticks"), f"{name}.timeout_ticks")
        elif "timeout_ticks" in state:
            raise ValueError(f"{name} 是终态，不能声明超时")
        phases[name] = phase
    if phases.get(initial) != "warmup":
        raise ValueError("initial 必须是 warmup 状态")
    transitions = workflow.get("transitions")
    if not isinstance(transitions, list) or len(transitions) > 1024:
        raise ValueError("transitions 必须是有界数组")
    edges = defaultdict(list)
    seen = set()
    for row in transitions:
        row = _object(row, "transition")
        _keys(row, "id from to outcome min_ticks max_ticks guard", "transition")
        id = _name(row.get("id"), "transition.id")
        source = _name(row.get("from"), f"{id}.from")
        target = _name(row.get("to"), f"{id}.to")
        outcome = _name(row.get("outcome"), f"{id}.outcome")
        if id in seen or source not in timeouts or target not in phases:
            raise ValueError(f"{id} 重复、引用未知状态或从终态离开")
        phase = phases[source]
        if outcome not in OUTCOMES or (outcome == "drift" and phase != "drift"):
            raise ValueError(f"{id} 的 outcome 与阶段不符")
        low = _number(row.get("min_ticks"), f"{id}.min_ticks")
        high = _number(row.get("max_ticks"), f"{id}.max_ticks", low, timeouts[source])
        if outcome == "timeout" and not low == high == timeouts[source]:
            raise ValueError(f"{id} 的 timeout 时长必须等于阶段超时")
        guard = _object(row.get("guard", {}), f"{id}.guard")
        _keys(guard, "attempts_remaining", f"{id}.guard")
        if "attempts_remaining" in guard and type(guard["attempts_remaining"]) is not bool:
            raise ValueError(f"{id} 的 attempts_remaining 必须是布尔值")
        edges[source].append(Edge(id, source, target, outcome, low, high,
                                  guard.get("attempts_remaining")))
        seen.add(id)
    return Config(initial, phases, edges, maximum, budget, cal_id, revision, life)


MESSAGES = {
    "BUDGET_EXCEEDED": "可达路径超出整批时间预算",
    "RETRY_EXHAUSTED": "可达路径在标定尝试预算耗尽后继续标定",
    "CALIBRATION_MISSING": "正式采集缺少通过验收的校准",
    "CALIBRATION_REVISION": "正式采集引用的校准与配置版本不匹配",
    "CALIBRATION_EXPIRES": "校准有效期未覆盖完整采集窗口",
    "UNSTABLE_ACQUISITION": "正式采集未满足预热和稳定判据",
    "CALIBRATION_NOT_VALIDATABLE": "校准验收缺少成功的标定尝试",
    "SUCCESS_WITHOUT_DRIFT": "正常完成路径缺少成功采集和漂移检查",
    "UNHANDLED_TIMEOUT": "超时路径未退出或返回预热、稳定检查或标定",
    "DEADLOCK": "可达非终态没有满足条件的出边",
    "ZERO_TIME_CYCLE": "可达路径能够在同一 tick 无限循环",
    "STATE_LIMIT": "达到探索状态上限，仍有未检查路径",
    "PATH_LIMIT": "达到单条路径的转移数上限，仍有未检查路径",
}


def _path(visit):
    steps = []
    current = visit
    while current.previous is not None:
        steps.append({"transition": current.edge.id,
                      "start_tick": current.previous.state.tick,
                      "end_tick": current.state.tick})
        current = current.previous
    return list(reversed(steps))


def _enabled(state, edge, config):
    if edge.attempts_remaining is None:
        return True
    # At the exit from calibrate the attempt just taken counts toward the limit.
    attempted = state.attempts + (config.phases[state.node] == "calibrate")
    return (attempted < config.max_attempts) == edge.attempts_remaining


def _step(old, edge, duration, config, revision):
    phase = config.phases[old.node]
    new = replace(old, node=edge.target, tick=old.tick + duration)
    outcome = edge.outcome
    if phase == "warmup":
        new = replace(new, warm=outcome == "ok", stable=False, pending=False,
                      issued=None, acquired=False)
    elif phase == "stabilize":
        new = replace(new, stable=old.warm and outcome == "ok",
                      pending=False, issued=None, acquired=False)
    elif phase == "calibrate":
        new = replace(new, attempts=old.attempts + 1, issued=None, acquired=False,
                      pending=old.stable and outcome == "ok")
        if new.attempts > config.max_attempts:
            return new, "RETRY_EXHAUSTED"
    elif phase == "validate":
        new = replace(new, pending=False, issued=None, acquired=False)
        if outcome == "ok" and not old.pending:
            return new, "CALIBRATION_NOT_VALIDATABLE"
        if outcome == "ok":
            new = replace(new, issued=new.tick)
    elif phase == "acquire":
        if old.issued is None:
            return new, "CALIBRATION_MISSING"
        if not old.warm or not old.stable:
            return new, "UNSTABLE_ACQUISITION"
        if config.revision != revision:
            return new, "CALIBRATION_REVISION"
        # Validity is half-open. A zero-duration acquisition still starts
        # at a valid tick; reaching expiry is allowed only at the end.
        if old.tick >= old.issued + config.life or new.tick > old.issued + config.life:
            return new, "CALIBRATION_EXPIRES"
        new = replace(new, acquired=outcome == "ok")
    elif phase == "drift" and outcome != "ok":
        new = replace(new, stable=False, pending=False, issued=None, acquired=False)
    if config.phases[new.node] == "done" and not (phase == "drift"
                                                  and outcome == "ok" and old.acquired):
        return new, "SUCCESS_WITHOUT_DRIFT"
    if outcome == "timeout" and config.phases[new.node] not in {
        "abort", "warmup", "stabilize", "calibrate"
    }:
        return new, "UNHANDLED_TIMEOUT"
    if new.tick > config.budget:
        return new, "BUDGET_EXCEEDED"
    return new, None


def _cycle(visit):
    current = visit.previous
    while current and current.state.tick == visit.state.tick:
        if current.state == visit.state:
            return True
        current = current.previous
    return False


def _witness(visit, config, revision):
    previous = visit.previous
    before = previous.state if previous else visit.state
    return {
        "path": _path(visit),
        "state": before.node,
        "target_state": visit.state.node,
        "transition": visit.edge.id if visit.edge else None,
        "start_tick": before.tick,
        "end_tick": visit.state.tick,
        "attempts": visit.state.attempts,
        "max_attempts": config.max_attempts,
        "retry_exhausted": visit.state.attempts >= config.max_attempts,
        "calibration": {
            "id": config.cal_id,
            "issued_tick": before.issued,
            "valid_until_tick": before.issued + config.life if before.issued is not None else None,
            "profile_revision": config.revision,
            "current_profile_revision": revision,
        },
    }


def _deadlocked(state, config):
    return (config.phases[state.node] not in TERMINAL and
            not any(_enabled(state, edge, config) for edge in config.edges[state.node]))


def _deadlock_witness(visit, config, revision):
    witness = _witness(visit, config, revision)
    state = visit.state
    witness["calibration"].update(
        issued_tick=state.issued,
        valid_until_tick=state.issued + config.life if state.issued is not None else None)
    witness.update(state=state.node, arrival_transition=witness["transition"],
                   transition=None, start_tick=state.tick, end_tick=state.tick)
    return witness


def explore_batch(workflow, *, profile_revision, max_states, on_transition=None):
    """BFS over all declared edge outcomes and every integer duration in range.

    Histories are kept distinct so an independent resource observer can replay
    intervals across edge boundaries. The cap counts queued and visited paths.
    A FAIL witness is shortest by number of transitions in this model.
    """
    config = _parse(workflow)
    revision = _name(profile_revision, "profile_revision")
    limit = _number(max_states, "max_states", 1, MAX_STATES)
    queue = deque([Visit(State(config.initial))])
    generated, checked_states, checked_transitions = 1, 0, 0
    greatest_depth = 0
    cutoff = None
    maxima = {"done": None, "abort": None}
    paths = {"done": 0, "abort": 0}

    def result(status, reason, witness=None):
        message = MESSAGES.get(reason, "在全部声明路径内满足批次安全约束")
        worst = max((ticks for ticks in maxima.values() if ticks is not None), default=None)
        location = None
        if witness:
            location = (f'workflow.transitions[{witness["transition"]}]' if witness["transition"]
                        else f'workflow.states.{witness["state"]}')
        return {"status": status, "reason": reason, "message": message, "witness": witness,
                "location": location,
                "checked_states": checked_states, "checked_transitions": checked_transitions,
                "state_limit": limit, "exploration_complete": status == "PASS",
                "path_step_limit": MAX_PATH_STEPS, "max_depth_checked": greatest_depth,
                "terminal_paths": paths, "observed_max_terminal_ticks": worst,
                "worst_success_ticks": maxima["done"] if status == "PASS" else None,
                "worst_abort_ticks": maxima["abort"] if status == "PASS" else None,
                "worst_duration_ticks": worst if status == "PASS" else None}

    while queue:
        visit = queue.popleft()
        checked_states += 1
        old = visit.state
        phase = config.phases[old.node]
        if phase in TERMINAL:
            paths[phase] += 1
            previous_max = maxima[phase]
            maxima[phase] = old.tick if previous_max is None else max(previous_max, old.tick)
            continue
        edges = [edge for edge in config.edges[old.node] if _enabled(old, edge, config)]
        if not edges:
            return result("FAIL", "DEADLOCK", _deadlock_witness(visit, config, revision))
        if visit.depth >= MAX_PATH_STEPS:
            cutoff = cutoff or "PATH_LIMIT"
            continue
        for edge in edges:
            for duration in range(edge.low, edge.high + 1):
                if generated >= limit:
                    cutoff = "STATE_LIMIT"
                    break
                new, violation = _step(old, edge, duration, config, revision)
                next_visit = Visit(new, visit, edge, visit.depth + 1)
                greatest_depth = max(greatest_depth, next_visit.depth)
                generated += 1
                checked_transitions += 1
                if on_transition is not None:
                    on_transition(_path(next_visit))
                if violation or _cycle(next_visit):
                    return result("FAIL", violation or "ZERO_TIME_CYCLE",
                                  _witness(next_visit, config, revision))
                if _deadlocked(new, config):
                    return result("FAIL", "DEADLOCK",
                                  _deadlock_witness(next_visit, config, revision))
                queue.append(next_visit)
    return result("UNKNOWN", cutoff) if cutoff else result("PASS", "ALL_PATHS")
