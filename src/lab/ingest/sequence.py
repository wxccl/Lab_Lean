"""Read a closed subset of Python syntax without importing or executing input."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction

from .files import IntakeError, Source

AST_LIMIT = 1000
VALUE_LIMIT = 10**15
MAX_LITERAL = 40

class OutsideSubset(ValueError):
    def __init__(self, node: ast.AST, detail: str):
        super().__init__(detail)
        self.line = getattr(node, "lineno", 1)
        self.detail = detail

@dataclass(frozen=True)
class Amount:
    value: Fraction
    in_ticks: bool

def _check_size(node: ast.AST, value: Fraction, in_ticks: bool) -> Amount:
    if abs(value.numerator) > VALUE_LIMIT or value.denominator > 10**18:
        raise OutsideSubset(node, "运算超出精确数值范围")
    return Amount(value, in_ticks)

def _number(node: ast.AST, values: dict[str, Amount], text: str, depth: int = 0) -> Amount:
    if depth > 24:
        raise OutsideSubset(node, "算式嵌套超过支持范围")
    if isinstance(node, ast.Name) and node.id in values:
        return values[node.id]
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        literal = (ast.get_source_segment(text, node) or "").replace("_", "")
        try:
            if not literal or len(literal) > MAX_LITERAL:
                raise ValueError
            if type(node.value) is int:
                return _check_size(node, Fraction(node.value), False)
            if "e" in literal.lower() and abs(int(literal.lower().split("e")[1])) > 18:
                raise ValueError
            return _check_size(node, Fraction(literal), False)
        except (OverflowError, ValueError) as exc:
            raise OutsideSubset(node, "数值超出支持范围") from exc
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        operand = _number(node.operand, values, text, depth + 1)
        return Amount(-operand.value if isinstance(node.op, ast.USub) else operand.value, operand.in_ticks)
    if isinstance(node, ast.BinOp):
        a = _number(node.left, values, text, depth + 1)
        b = _number(node.right, values, text, depth + 1)
        match node.op:
            case ast.Add() if a.in_ticks == b.in_ticks:
                return _check_size(node, a.value + b.value, a.in_ticks)
            case ast.Sub() if a.in_ticks == b.in_ticks:
                return _check_size(node, a.value - b.value, a.in_ticks)
            case ast.Mult() if not (a.in_ticks and b.in_ticks):
                return _check_size(node, a.value * b.value, a.in_ticks or b.in_ticks)
            case ast.Div() if not b.in_ticks and b.value:
                return _check_size(node, a.value / b.value, a.in_ticks)
    raise OutsideSubset(node, "无法在支持的范围内将时间换算为精确 tick")

def call_diagnostic(source: Source, line: int) -> dict | None:
    """Describe a direct, unsupported call without evaluating arguments or callbacks."""
    tree = ast.parse(source.as_text())
    assigned = {}
    for stmt in tree.body:
        if stmt.lineno > line:
            break
        if isinstance(stmt, ast.Assign):
            for target in stmt.targets:
                if isinstance(target, ast.Name):
                    assigned[target.id] = stmt.lineno
        if stmt.lineno != line or not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
            continue
        call = stmt.value
        if not isinstance(call.func, ast.Attribute) or not isinstance(call.func.value, ast.Name):
            continue
        method = call.func.attr
        path = f"{call.func.value.id}.{method}"
        if method in {"add_function", "call_function", "run_function"}:
            return {"status": "UNSUPPORTED", "call": path, "line": line,
                    "reason": "UNTRUSTED_CALLBACK", "executed": False}
        for arg in call.keywords:
            if arg.arg == "phase" and isinstance(arg.value, ast.Constant) and type(arg.value.value) in (float, int):
                return {"status": "UNKNOWN", "call": path, "line": line,
                        "reason": "LITERAL_PHASE", "phase_literal": ast.get_source_segment(source.as_text(), arg.value),
                        "prior_assignments_not_used_by_phase": assigned}
    return None


def parse_sequence(source: Source, source_id: str, *,
                   include_tick_declaration: bool = False) -> tuple[dict | None, str, str, int | None]:
    """Return the pulse or the first known unsupported source line."""
    text = source.as_text()
    try:
        tree = ast.parse(text, filename=source.name)
    except (SyntaxError, ValueError, RecursionError) as exc:
        line = getattr(exc, "lineno", None)
        if isinstance(exc, SyntaxError) and exc.msg.startswith("Missing parentheses in call to 'print'"):
            return (None, "LEGACY_PRINT_SYNTAX",
                    f"{source.name}:{line}。检测到旧式 print 语句，无法静态重建时序。", line)
        raise IntakeError(f"invalid Python syntax: {source.name}:{line or 1}") from exc

    if sum(1 for _ in ast.walk(tree)) > AST_LIMIT:
        # The limit applies to the whole module. Cite its first statement.
        return None, "SEQUENCE_LIMIT", f"{source.name} 的语法节点数超过静态提取上限。", tree.body[0].lineno

    values = {"tick": Amount(Fraction(1), True)}
    assigned_tick = False
    tick_declaration = {}
    edges: list[tuple[str, str, int, int]] = []
    try:
        for index, stmt in enumerate(tree.body):
            if index == 0 and isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
                if isinstance(stmt.value.value, str):
                    continue
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                name = stmt.targets[0].id
                val = _number(stmt.value, values, text)
                if name == "tick":
                    if assigned_tick or len(values) > 1 or edges or val.in_ticks or val.value <= 0:
                        raise OutsideSubset(stmt, "tick 必须在使用前绑定一次，且取值为正")
                    assigned_tick = True
                    if include_tick_declaration:
                        tick_declaration = {"tick_seconds": str(val.value), "tick_line": stmt.lineno}
                else:
                    if any(edge[0] == name for edge in edges):
                        raise OutsideSubset(stmt, "脉冲通道不能重新绑定")
                    values[name] = val
                continue
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                call = stmt.value
                func = call.func
                if (isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name)
                        and len(func.value.id) <= 128 and func.value.id not in values
                        and func.attr in {"go_high", "go_low"}
                        and len(call.args) == 1 and not call.keywords):
                    time = _number(call.args[0], values, text)
                    if not time.in_ticks or time.value.denominator != 1:
                        raise OutsideSubset(stmt, "边沿位置必须是整数 tick")
                    edges.append((func.value.id, func.attr, int(time.value), stmt.lineno))
                    continue
            raise OutsideSubset(stmt, "该语句或调用超出静态门控支持范围")
    except OutsideSubset as exc:
        return None, "UNSUPPORTED_SEQUENCE", f"{source.name}:{exc.line}. {exc.detail}.", exc.line

    if len(edges) != 2:
        return None, "NO_SINGLE_PULSE", f"{source.name}。需要同一通道的一对边沿。", None
    on, off = edges
    if on[0] != off[0] or (on[1], off[1]) != ("go_high", "go_low"):
        return None, "NO_SINGLE_PULSE", f"{source.name}:{off[3]}。需要同一通道依次调用 go_high 和 go_low。", off[3]
    return {
        "channel": on[0], "start": on[2], "end": off[2], "unit": "tick",
        "on_location": {"source_id": source_id, "line": on[3]},
        "off_location": {"source_id": source_id, "line": off[3]},
        **tick_declaration,
    }, "", "", None
