"""Conditional parity on frozen herald and signal roles."""
from fractions import Fraction
from math import comb, fsum, isfinite


KERNEL = "finite-spin-rotated-parity"
FLIP_SCOPE = "signal-only-fixed-herald"


def _integer(value, name, *, maximum=10**9):
    if type(value) is not int or not 0 <= value <= maximum:
        raise ValueError(f"{name} 必须为 0 到 {maximum} 内的整数")
    return value


def _q(value, name):
    if type(value) not in (int, str) or len(str(value)) > 96:
        raise ValueError(f"{name} 需要确切有理数")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{name} 需要确切有理数") from exc


def _joint_rows(joint, data_field):
    if not isinstance(joint, list) or len(joint) > 4096:
        raise ValueError("联合分布行数无效")
    keys = set()
    for row in joint:
        if not isinstance(row, dict) or set(row) != {"H", "S", data_field}:
            raise ValueError(f"联合表每行必须包含 H、S 和 {data_field}")
        key = (_integer(row["H"], "H"), _integer(row["S"], "S"))
        if key in keys:
            raise ValueError("联合表重复 H、S 单元")
        keys.add(key)
        yield *key, row[data_field]


def conditional_parity(joint, herald_count):
    """Model masses and parity only, with empirical inference handled separately."""
    h = _integer(herald_count, "herald_count")
    masses, retained, signed = [], [], []
    for herald, signal, p in _joint_rows(joint, "p"):
        if type(p) not in (int, float) or not 0 <= p <= 1 or not isfinite(p):
            raise ValueError("联合概率需要有限值且位于 [0,1]")
        masses.append(p)
        if herald == h:
            retained.append(p)
            signed.append(p if signal % 2 == 0 else -p)
    if abs(fsum(masses) - 1) > 1e-10:
        raise ValueError("联合分布未归一化")
    mass = fsum(retained)
    return mass, fsum(signed) / mass if mass > 0 else None


def _interval(center, radius):
    return [str(max(Fraction(-1), center - radius)), str(min(Fraction(1), center + radius))]


def _tail_bound(n, radius, family):
    # A length-two observation range gives exp(-n * radius^2 / 2).
    # The positive partial exponential series is a rigorous lower bound
    # on exp(x), so its reciprocal bounds the failure probability above.
    x = n * radius**2 / 2
    total, term = Fraction(1), Fraction(1)
    for j in range(1, 21):
        term *= x / j
        total += term
    return min(Fraction(1), 2 * family / total)


def _binomial_tail(trials, minimum, probability):
    return sum((comb(trials, j) * probability**j * (1-probability)**(trials-j)
                for j in range(minimum, trials+1)), Fraction(0))


def _statistics(stats, count, center, flip_error):
    keys = {"iid", "frozen_before_data", "drift_handled", "fixed_event",
            "family_size", "alpha", "radius", "min_samples", "planned_trials",
            "anticipated_herald_probability"}
    if not isinstance(stats, dict) or set(stats) - keys:
        raise ValueError("statistics 中含未知字段")
    guards = ["iid", "frozen_before_data", "drift_handled", "fixed_event"]
    if any(stats.get(k) is not True for k in guards):
        return {"status": "UNKNOWN", "reason": "STATISTICAL_ASSUMPTIONS_MISSING",
                "missing_assumptions": [k for k in guards if stats.get(k) is not True]}
    minimum = _integer(stats.get("min_samples", 1), "min_samples")
    family = _integer(stats.get("family_size"), "family_size")
    alpha = _q(stats.get("alpha"), "alpha")
    radius = _q(stats.get("radius"), "radius")
    if not 0 < alpha < 1 or not 0 < radius <= 2 or not family or not minimum:
        raise ValueError("统计阈值超出所支持的范围")
    upper = _tail_bound(count, radius, family)
    explicit_power = "planned_trials" in stats or "anticipated_herald_probability" in stats
    power = None
    if explicit_power:
        trials = _integer(stats.get("planned_trials"), "planned_trials", maximum=512)
        p = _q(stats.get("anticipated_herald_probability"), "anticipated_herald_probability")
        if not 0 <= p <= 1:
            raise ValueError("预计 herald 概率需要位于 [0,1]")
        if p.denominator.bit_length() * trials > 12000:
            raise ValueError("样本产率的精确二项证书超出算术域")
        power = str(_binomial_tail(trials, minimum, p))
    supported = count >= minimum and upper <= alpha
    return {"status": "PASS" if supported else "UNKNOWN",
            "reason": "HOEFFDING_UNION_BOUND" if supported else "SIMULTANEOUS_BOUND_UNAVAILABLE",
            "conditional_interval": _interval(center, radius + flip_error) if supported else None,
            "upper_family_failure_probability": str(upper), "alpha": str(alpha),
            "conditional_count": count, "min_samples": minimum,
            "prospective_probability_enough_heralds": power,
            "scope": "fixed conditional event; prospective probability is a separate binomial sample-yield calculation"}


def _result(status, reason, message, *, actual=None, witness=None, lean=None):
    out = {"status": status, "reason": reason, "message": message, "actual": actual,
           "witness": witness}
    if lean is not None:
        out["lean"] = lean
    return out


def evaluate_measurement(spec):
    """Exact count replay and optional conditional confidence under declared assumptions."""
    keys = {"kernel", "herald_mode", "signal_mode", "herald_count", "joint_counts",
            "classification_flips", "classification_scope", "min_herald_count", "statistics", "input_kernel"}
    if not isinstance(spec, dict) or set(spec) - keys:
        raise ValueError("读出输入含不支持的字段")
    if "input_kernel" in spec:
        if not all(isinstance(spec.get(k), str) and spec[k] for k in ("input_kernel", "kernel")):
            raise ValueError("必须声明目标和实际读出核")
        if spec["input_kernel"] != spec["kernel"]:
            return _result("FAIL", "KERNEL_MISMATCH", "读出核与指定核不同",
                           witness={"required": spec["kernel"], "actual": spec["input_kernel"]})
    if spec.get("kernel") != KERNEL:
        return _result("UNKNOWN", "KERNEL_UNSUPPORTED",
                       "当前核只支持有限粒子数旋转宇称",
                       actual={"kernel": spec.get("kernel"), "required_kernel": KERNEL})
    roles = {"herald": spec.get("herald_mode"), "signal": spec.get("signal_mode")}
    if None in roles.values():
        return _result("UNKNOWN", "ROLES_UNKNOWN", "缺少冻结的 herald 或 signal 角色", actual=roles)
    if roles != {"herald": "H", "signal": "S"}:
        witness = {"herald": "H", "signal": "S"}
        if roles == {"herald": "S", "signal": "H"} and "herald_count" in spec and "joint_counts" in spec:
            h = _integer(spec["herald_count"], "herald_count")
            counts = [(a, b, _integer(n, "count")) for a,b,n in _joint_rows(spec["joint_counts"], "count")]
            witness["expected_denominator"] = sum(n for a,b,n in counts if a == h)
            witness["swapped_denominator"] = sum(n for a,b,n in counts if b == h)
        return _result("FAIL", "ROLE_MISMATCH", "herald 和 signal 的定义与冻结角色不符",
                       actual=roles, witness=witness)
    h = _integer(spec.get("herald_count"), "herald_count")
    floor = _integer(spec.get("min_herald_count", 1), "min_herald_count")
    if floor == 0:
        raise ValueError("min_herald_count 必须为正")
    flips = _integer(spec.get("classification_flips", 0), "classification_flips")
    even = odd = all_count = 0
    for herald, signal, raw in _joint_rows(spec.get("joint_counts"), "count"):
        count = _integer(raw, "count")
        all_count += count
        if herald == h:
            if signal % 2:
                odd += count
            else:
                even += count
    n = even + odd
    actual = {"kernel": KERNEL, "herald_count": h, "even": even, "odd": odd,
              "retained_count": n, "total_count": all_count,
              "herald_fraction": str(Fraction(n, all_count)) if all_count else None,
              "parity": str(Fraction(even-odd, n)) if n else None,
              "parity_interval": None}
    if n == 0:
        return _result("UNKNOWN", "EMPTY_HERALD", "herald 条件组为空，宇称无定义", actual=actual)
    if n < floor:
        return _result("UNKNOWN", "HERALD_TOO_SMALL", "herald 条件组低于预先声明的样本下限",
                       actual=actual)
    if flips > n:
        raise ValueError("分类翻转数不能超过条件组样本量")
    if flips and spec.get("classification_scope") != FLIP_SCOPE:
        return _result("UNKNOWN", "FLIP_SCOPE_UNSUPPORTED",
                       "2k/n 只适用于保留组不变且仅信号宇称可能翻转", actual=actual)
    center = Fraction(even-odd, n)
    error = Fraction(2 * flips, n)
    actual["parity_interval"] = _interval(center, error)
    actual["classification_allowance"] = str(error)
    lean = {"template": "Parity.lean", "declaration": "LabLean.Parity.CountClaim",
            "arguments": [even, odd, even-odd, n, flips]}
    if "statistics" in spec:
        stats = _statistics(spec["statistics"], n, center, error)
        actual["statistics"] = stats
        if stats["status"] != "PASS":
            return _result("UNKNOWN", stats["reason"], "统计推断的声明或同时误差界未满足",
                           actual=actual, lean=lean)
    return _result("PASS", "CONDITIONAL_PARITY_REPLAYED", "条件组、宇称和分类界已按给定输入重算",
                   actual=actual, lean=lean)
