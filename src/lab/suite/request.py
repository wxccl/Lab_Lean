"""Static subset for direct Labscript DO and AO requests."""
import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import io
from pathlib import Path
import tokenize

MAX_SOURCE_BYTES = 2_000_000
MAX_TICK = 10**12
TIME_UNITS_NS = {"ns": 1, "us": 1_000, "ms": 1_000_000, "s": 1_000_000_000}


@dataclass(frozen=True)
class Quantity:
    value: Fraction
    time: bool = False


def read_script(path: Path):
    if path.is_symlink() or getattr(path, "is_junction", lambda: False)():
        raise ValueError("时序入口必须是实际文件")
    with path.open("rb") as stream:
        data = stream.read(MAX_SOURCE_BYTES + 1)
    if len(data) > MAX_SOURCE_BYTES:
        raise ValueError("源码超出静态分析上限")
    digest = hashlib.sha256(data).hexdigest()
    encoding = tokenize.detect_encoding(io.BytesIO(data).readline)[0]
    return data.decode(encoding).replace("\r\n", "\n").replace("\r", "\n"), digest


def _bounded(quantity):
    if (abs(quantity.value.numerator).bit_length() > 180 or
            quantity.value.denominator.bit_length() > 180):
        raise ValueError("超出精确运算范围")
    return quantity


def _quantity(expr, env, depth=0):
    if depth > 48:
        raise ValueError("表达式嵌套超出范围")
    step = depth + 1
    if isinstance(expr, ast.Constant) and type(expr.value) in (int, float):
        return _bounded(Quantity(Fraction(str(expr.value))))
    if isinstance(expr, ast.Name) and expr.id in env:
        return env[expr.id]
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub)):
        q = _quantity(expr.operand, env, step)
        return Quantity(-q.value if isinstance(expr.op, ast.USub) else q.value, q.time)
    if isinstance(expr, ast.BinOp):
        a = _quantity(expr.left, env, step)
        b = _quantity(expr.right, env, step)
        op = expr.op
        if isinstance(op, (ast.Add, ast.Sub)) and a.time == b.time:
            return _bounded(Quantity(a.value + b.value if isinstance(op, ast.Add)
                                     else a.value - b.value, a.time))
        if isinstance(op, ast.Mult) and not (a.time and b.time):
            return _bounded(Quantity(a.value * b.value, a.time or b.time))
        if isinstance(op, ast.Div) and b.value and not (b.time and not a.time):
            return _bounded(Quantity(a.value / b.value, a.time and not b.time))
    raise ValueError("表达式未封闭或量纲不符")


def _tick(expr, env, config):
    q = _quantity(expr, env)
    if not q.time and config.get("bare_time_seconds") is not True:
        raise ValueError("隐式秒制未获配置许可，需要显式时间单位")
    k = q.value / env["tick"].value
    if k.denominator != 1 or not 0 <= k <= MAX_TICK:
        raise ValueError("时间必须落在配置的非负整数 tick，超界或量化策略未知")
    return int(k)


def parse_requests(source, tick_ns, *, expanded_globals=None, config=None):
    """Return the known prefix plus a first unsupported source span."""
    config = config or {}
    try:
        tree = ast.parse(source)
    except (SyntaxError, MemoryError, RecursionError) as exc:
        return [], {"line":getattr(exc, "lineno", None) or 1,
                    "reason":"SOURCE_SYNTAX", "message":"源码无法静态解析"}
    units = {"tick": tick_ns, **TIME_UNITS_NS}
    env = {k: Quantity(Fraction(v, 10**9), True) for k, v in units.items()}
    for k,v in (expanded_globals or {}).items():
        if k not in env and type(v) in (int, float):
            env[k] = _bounded(Quantity(Fraction(str(v))))
    events = []
    assignments = {}
    stop_tick = None
    for node in tree.body:
        try:
            if isinstance(node, ast.ImportFrom) and node.module == "labscript" and not node.level:
                continue
            if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                continue
            if isinstance(node, ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
                name = node.targets[0].id
                if name in units or name in {"start","stop"}:
                    raise ValueError("不能覆盖核验时基或时序入口")
                env[name] = _quantity(node.value, env)
                assignments[name] = node.lineno
                continue
            call = node.value if isinstance(node, ast.Expr) else None
            if not isinstance(call, ast.Call) or call.keywords:
                raise ValueError("包含未解析的语句、参数或动态控制流")
            f = call.func
            if isinstance(f, ast.Name):
                if f.id == "start" and not call.args and not events and stop_tick is None:
                    continue
                if f.id == "stop" and len(call.args) == 1 and stop_tick is None:
                    stop_tick = _tick(call.args[0], env, config)
                    continue
            if stop_tick is not None:
                raise ValueError("停止声明后还有未解释的调用")
            if not isinstance(f,ast.Attribute) or not isinstance(f.value,ast.Name):
                raise ValueError("不是已覆盖的直接设备调用")
            if f.value.id in env:
                raise ValueError("设备名已被标量赋值或参数遮盖")
            kind, val = "digital", f.attr == "go_high"
            if f.attr in ("go_high","go_low") and len(call.args)==1:
                pass
            elif f.attr == "constant" and len(call.args)==2:
                q = _quantity(call.args[1],env)
                if q.time:
                    raise ValueError("AO 值不能用时间单位")
                kind, val = "analog", str(q.value)
            else:
                raise ValueError("器件方法超出当前请求侧语法")
            events.append({"channel":f.value.id,"tick":_tick(call.args[0],env,config),
                           "kind":kind,"value":val,"line":call.lineno})
            bindings = {ref.id: assignments[ref.id] for arg in call.args for ref in ast.walk(arg)
                        if isinstance(ref, ast.Name) and ref.id in assignments}
            if bindings:
                events[-1]["local_bindings"] = bindings
        except (ValueError, ZeroDivisionError, OverflowError, RecursionError) as exc:
            return events, {"line":node.lineno, "reason":"STATIC_REQUEST_UNSUPPORTED",
                            "message":str(exc)}
    if not events:
        return [], {"line":1,"reason":"NO_REQUESTS","message":"输入没有受支持的 DO/AO 请求"}
    if stop_tick is not None and any(e["tick"] >= stop_tick for e in events):
        return events, {"line":1,"reason":"STOP_BOUNDS","message":"请求边沿落在 stop 时刻或之后"}
    return events, None
