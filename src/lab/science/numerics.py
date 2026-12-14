"""Exact interval arithmetic for bounded simulation checks."""
from fractions import Fraction
from functools import lru_cache


def integer_enclosure(lo, hi, scale):
    """Integer endpoints after scaling, rounded towards the exterior."""
    if type(scale) is not int or scale <= 0 or lo > hi:
        raise ValueError("向外取整的区间或比例无效")
    return (lo * scale // 1, -(-hi * scale // 1))


def threshold_status(lo, hi, threshold):
    """Pass if proven inside an inclusive upper limit; fail if disproven."""
    if lo > hi:
        raise ValueError("偏差界的下端超过上端")
    if hi <= threshold:
        return "PASS"
    if lo > threshold:
        return "FAIL"
    return "UNKNOWN"


def refinement_evidence(values):
    """Successive halving at one point only estimates observed convergence."""
    if len(values) != 3:
        raise ValueError("需要三组逐次二分的结果")
    coarse, middle, fine = map(Fraction, values)
    change = middle - fine
    return {"status": "UNKNOWN", "claim": "continuous_uniform_bound",
            "difference_ratio": str((coarse-middle)/change) if change else None,
            "missing": ["truncation_bound", "unsampled_domain_bound"]}


def _atan_bracket(inverse, pairs):
    subtotal = Fraction()
    for term in range(pairs * 2):
        subtotal += Fraction((-1)**term, (2*term+1)*inverse**(2*term+1))
    return subtotal, subtotal + Fraction(1, (4*pairs+1)*inverse**(4*pairs+1))


@lru_cache(maxsize=1)
def pi_interval():
    """Bound the short decimal interval with Machin's identity and alternating sums."""
    lo, hi = Fraction("3.141592653589793238"), Fraction("3.141592653589793239")
    a, b = _atan_bracket(5, 12)
    c, d = _atan_bracket(239, 12)
    if not lo <= 16*a - 4*d <= 16*b - 4*c <= hi:
        raise ArithmeticError("Machin π 包络核对未通过")
    return lo, hi


def cosh_minus_one_bracket(low, high, terms=24):
    """Use monotonicity, positive Taylor terms and their decreasing ratios."""
    if not 0 <= low <= high or terms < 1:
        raise ValueError("cosh 级数的输入域无效")

    def partial(x):
        total, term = Fraction(), Fraction(1)
        for j in range(1, terms + 1):
            term *= x*x / ((2*j-1)*(2*j))
            total += term
        return total, term

    low_sum, _ = partial(low)
    high_sum, last = partial(high)
    ratio = high*high / ((2*terms+1)*(2*terms+2))
    if not ratio < 1:
        raise ValueError("无法建立级数尾项几何上界")
    return low_sum, high_sum + last * ratio / (1-ratio)
