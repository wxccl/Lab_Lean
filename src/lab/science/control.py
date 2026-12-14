"""Exact affine instrument transfer and conditional control bounds."""
from fractions import Fraction
from math import ceil, floor
import re


def rational(value, where):
    if type(value) is int and abs(value) <= 10**16:
        return Fraction(value)
    if isinstance(value, str) and re.fullmatch(r"[+-]?\d{1,16}(?:/\d{1,16}|\.\d{1,16})?", value):
        try:
            return Fraction(value)
        except ZeroDivisionError as exc:
            raise ValueError(f"{where} 分母不能是零") from exc
    raise ValueError(f"{where} 需要有界整数或精确有理数字符串")


def fields(obj, required, optional=(), *, where):
    if not isinstance(obj, dict):
        raise ValueError(f"{where} 需要 JSON 对象")
    required = set(required.split()) if isinstance(required, str) else set(required)
    if required - obj.keys() or obj.keys() - required - set(optional):
        raise ValueError(f"{where} 字段缺失或无法识别")
    return obj


def interval(value, where):
    if not isinstance(value, list) or len(value) != 2:
        raise ValueError(f"{where} 需要两个端点")
    lo, hi = [rational(v, where) for v in value]
    if lo > hi:
        raise ValueError(f"{where} 端点反序")
    return lo, hi


def label(value, where):
    if not isinstance(value, str) or not value.strip() or len(value) > 96:
        raise ValueError(f"{where} 需要标识")
    return value


def coefficients(obj, where):
    if not isinstance(obj, dict) or len(obj) > 64:
        raise ValueError(f"{where} 需要有界系数表")
    return {label(k, where): rational(v, where) for k, v in obj.items()}


def outcome(status, reason, message, actual=None, witness=None):
    return {"status": status, "reason": reason, "message": message,
            "actual": actual or {}, "witness": witness}


def _window(value, where):
    a, b = interval(value, where)
    if not 0 <= a < b or a.denominator != 1 or b.denominator != 1:
        raise ValueError(f"{where} 需要非空整数 tick 半开窗口")
    return a, b


def _nominal_safe_grid(gain, offset, radius, target, domain, step):
    """Integer command index interval for robust inclusion. The grid starts at domain[0]."""
    first, last = domain
    low, high = target[0] + radius, target[1] - radius
    if low > high:
        return 1, 0
    last_index = floor((last - first) / step)
    if gain == 0:
        return (0, last_index) if low <= offset <= high else (1, 0)
    roots = sorted(((low - offset) / gain, (high - offset) / gain))
    return (max(0, ceil((roots[0] - first) / step)),
            min(last_index, floor((roots[1] - first) / step)))


def _forward(command, gain, offset, coeffs, residual):
    nominal = gain * command + offset
    radius = sum(map(abs, coeffs.values()), residual)
    return nominal, nominal - radius, nominal + radius


def evaluate_control(spec):
    """Check a concrete command, or synthesize the exact robust grid of commands.

    Each named drift is one shared latent in [-1,1]. An independent residual
    contributes the declared bounded interval. The target is unwrapped.
    """
    fields(spec, "transfer request", where="control spec")
    transfer = fields(spec["transfer"], "id revision mode valid command_domain command_step output_unit gain offset drift residual",
                      ("command_unit",), where="transfer")
    request = fields(spec["request"], "revision mode window shape detuning_hz target",
                     ("command", "reference_drift", "require_unique", "command_unit"), where="request")
    for name in ("id", "revision", "mode"):
        label(transfer[name], f"transfer.{name}")
    for name in ("revision", "mode", "shape"):
        label(request[name], f"request.{name}")
    valid = _window(transfer["valid"], "transfer.valid")
    window = _window(request["window"], "request.window")
    domain = interval(transfer["command_domain"], "transfer.command_domain")
    target = interval(request["target"], "request.target")
    step = rational(transfer["command_step"], "transfer.command_step")
    gain, offset, residual = [rational(transfer[k], f"transfer.{k}")
                              for k in ("gain", "offset", "residual")]
    detuning = rational(request["detuning_hz"], "request.detuning_hz")
    unit = transfer["output_unit"]
    command_unit = transfer.get("command_unit", "count")
    if (step <= 0 or residual < 0 or unit not in ("Hz", "turn", "tick")
            or command_unit not in ("count", "V")):
        raise ValueError("步长、残差或单位无效")
    if "require_unique" in request and type(request["require_unique"]) is not bool:
        raise ValueError("require_unique 需要布尔值")
    if command_unit == "count" and (domain[0].denominator != 1 or step.denominator != 1):
        raise ValueError("count 网格需要整数原点和步长")

    summary = {"calibration_id": transfer["id"], "evidence": "AFFINE_BOX_MODEL",
               "command_unit": command_unit, "output_unit": unit,
               "target": list(map(str, target)), "valid": list(map(str, valid)),
               "window": list(map(str, window)), "empirical": "NOT_RUN"}
    if request.get("command_unit", command_unit) != command_unit:
        return outcome("UNKNOWN", "COMMAND_UNIT_MISMATCH", "命令单位与标定不一致", summary)
    if any(request[k] != transfer[k] for k in ("revision", "mode")):
        return outcome("UNKNOWN", "CALIBRATION_SCOPE_MISMATCH", "设备模式或标定版本不匹配", summary)
    if not valid[0] <= window[0] < window[1] <= valid[1]:
        return outcome("UNKNOWN", "CALIBRATION_EXPIRED", "标定有效期未覆盖完整操作窗", summary)
    if request["shape"] != "square" or unit == "turn" and detuning != 0:
        return outcome("UNKNOWN", "MODEL_OUTSIDE_SCOPE", "当前传递仅覆盖方波，旋转角映射另要求共振", summary)

    device = coefficients(transfer["drift"], "transfer.drift")
    reference = coefficients(request.get("reference_drift", {}), "request.reference_drift")
    net = {k: device.get(k, Fraction(0)) - reference.get(k, Fraction(0))
           for k in sorted(device.keys() | reference.keys())}
    radius = sum(map(abs, net.values()), residual)
    summary.update(net_drift={k: str(v) for k, v in net.items()}, radius=str(radius),
                   drift_semantics="same named latent in [-1,1], independent residual interval")
    if "command" not in request:
        start, end = _nominal_safe_grid(gain, offset, radius, target, domain, step)
        if start > end:
            summary.update(first_candidate_index=start, last_candidate_index=end)
            return outcome("FAIL", "NO_ROBUST_GRID_COMMAND", "标定网格没有覆盖全目标误差的命令",
                           summary, {"first_candidate_index": start, "last_candidate_index": end})
        low_command, high_command = [domain[0] + index * step for index in (start, end)]
        # Check inverse results by a separate forward evaluation on both extrema.
        confirmed = [_forward(cmd, gain, offset, net, residual) for cmd in (low_command, high_command)]
        if any(lo < target[0] or hi > target[1] for _, lo, hi in confirmed):
            raise RuntimeError("inverse and independent forward checks disagree")
        summary.update(feasible_commands={"first": str(low_command), "last": str(high_command),
                                          "step": str(step), "count": end - start + 1},
                       independently_verified_endpoints=[list(map(str, row[1:])) for row in confirmed])
        if end > start and request.get("require_unique", False):
            return outcome("UNKNOWN", "INVERSE_NOT_UNIQUE", "逆映射有多个可核验的命令，需指定选择规则", summary)
        return outcome("PASS", "INVERSE_GRID_CONFIRMED", "已求出并正算核对可行命令网格", summary)

    command = rational(request["command"], "request.command")
    summary["command"] = str(command)
    if not domain[0] <= command <= domain[1]:
        return outcome("UNKNOWN", "COMMAND_OUTSIDE_CALIBRATION", "请求超出标定命令域", summary)
    if ((command - domain[0]) / step).denominator != 1:
        return outcome("FAIL", "COMMAND_OFF_GRID", "请求不在声明的命令网格上", summary,
                       {"command": str(command), "origin": str(domain[0]), "step": str(step)})
    nominal, lo, hi = _forward(command, gain, offset, net, residual)
    summary.update(nominal=str(nominal), enclosure=[str(lo), str(hi)])
    if target[0] <= lo and hi <= target[1]:
        return outcome("PASS", "ROBUST_TRANSFER_BOUND", "传递模型在整个声明漂移域内满足目标", summary)
    direction = -1 if lo < target[0] else 1
    extreme = lo if direction == -1 else hi
    witness = {"command": str(command), "output": str(extreme),
               "latents": {key: direction * (1 if val > 0 else -1) if val else 0
                           for key, val in net.items()}, "residual": str(direction * residual)}
    return outcome("FAIL", "TRANSFER_BOUND_EXCEEDED", "找到模型允许的漂移反例", summary, witness)
