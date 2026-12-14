"""Reproducible synthetic calibration with an exact affine fit."""
from fractions import Fraction
from hashlib import sha256

from .control import fields, interval, outcome, rational


def _points(rows, where):
    if not isinstance(rows, list) or not rows or len(rows) > 64:
        raise ValueError(f"{where} 需要 1–64 个扫描点")
    return [rational(x, where) for x in rows]


def _noise(seed, stream, amplitude):
    """A versioned discrete synthetic distribution with support in [-amplitude, amplitude]."""
    digest = sha256(f"lab-lean-cal-v1|{seed}|{stream}".encode("ascii")).digest()
    return amplitude * Fraction(int.from_bytes(digest[:4], "big") % 2049 - 1024, 1024)


def _fit(samples):
    # The optimizer receives training samples only. Truth and holdout are
    # inputs to the simulator and auditor, never to this fit.
    xs, ys = zip(*samples)
    n = len(xs)
    xbar = sum(xs) / n
    ybar = sum(ys) / n
    sxx = sum((x - xbar) ** 2 for x in xs)
    if not sxx:
        return None
    m = sum((x - xbar) * (y - ybar) for x, y in samples) / sxx
    return m, ybar - m * xbar, xbar, sxx


def _predict(x, fit, groups, assumed_drift, assumed_noise):
    gain, offset, xbar, sxx = fit
    n = sum(map(len, groups))
    # OLS prediction is a linear functional of the observed data.
    # We compose shared coefficients before applying the box bound.
    t = (x - xbar) / sxx
    weights = [[Fraction(1, n) + t * (p - xbar) for p,_ in group] for group in groups]
    radius = assumed_drift * sum(abs(sum(row)) for row in weights)
    radius += assumed_noise * sum(abs(weight) for row in weights for weight in row)
    center = gain * x + offset
    return center, radius


def evaluate_calibration(spec):
    fields(spec, "seed rounds holdout domain truth noise prediction_tolerance",
           ("training_ids", "holdout_ids"), where="virtual calibration")
    if type(spec["seed"]) is not int or not 0 <= spec["seed"] < 2**32:
        raise ValueError("seed 需要无符号 32 位整数")
    seed = spec["seed"]
    raw_rounds = spec["rounds"]
    if not isinstance(raw_rounds, list) or not 2 <= len(raw_rounds) <= 16:
        raise ValueError("需要 2–16 轮训练扫描")
    rounds = [_points(row, "rounds") for row in raw_rounds]
    if sum(map(len, rounds)) > 256:
        raise ValueError("训练点数量超过 256")
    holdout = _points(spec["holdout"], "holdout")
    if "training_ids" in spec or "holdout_ids" in spec:
        training_ids, holdout_ids = spec.get("training_ids"), spec.get("holdout_ids")
        for ids, count in ((training_ids, len(rounds)), (holdout_ids, len(holdout))):
            if (not isinstance(ids, list) or len(ids) != count
                    or not all(isinstance(k, str) and k.strip() for k in ids)):
                raise ValueError("训练轮次和留出样本需各自绑定批次 ID")
        shared = sorted(set(training_ids).intersection(holdout_ids))
        if shared:
            return {"status": "FAIL", "reason": "HOLDOUT_LEAKAGE", "message": "训练与留出批次重叠",
                    "witness": {"shared_ids": shared}}
    domain = interval(spec["domain"], "domain")
    truth = fields(spec["truth"], "gain offset", ("quadratic",), where="truth")
    gain = rational(truth["gain"], "truth.gain")
    offset = rational(truth["offset"], "truth.offset")
    quadratic = rational(truth.get("quadratic", 0), "truth.quadratic")
    noise = fields(spec["noise"], "round_drift shot assumed_round_drift assumed_shot", where="noise")
    drift, shot, declared_drift, declared_shot = [rational(noise[k], f"noise.{k}") for k in
                                                 ("round_drift", "shot", "assumed_round_drift", "assumed_shot")]
    tolerance = rational(spec["prediction_tolerance"], "prediction_tolerance")
    if min(drift, shot, declared_drift, declared_shot, tolerance) < 0:
        raise ValueError("噪声幅度和容差不能为负")
    training = {p for row in rounds for p in row}
    if training.intersection(holdout) or len(set(holdout)) != len(holdout):
        raise ValueError("留出点必须彼此独立且不与训练扫描点重合")

    def latent(x):
        return (quadratic * x + gain) * x + offset

    def observe(x, group, i):
        shift = _noise(seed, f"{group}/round", drift)
        error = _noise(seed, f"{group}/sample/{i}", shot)
        return latent(x) + shift + error

    summary = {"source": "SIMULATED", "empirical": "NOT_RUN", "generator": "sha256-grid-v1",
               "seed": seed, "fit_model": "AFFINE_OLS", "rounds": [], "holdout": [],
               "prediction_tolerance": str(tolerance)}
    if not all(domain[0] <= x <= domain[1] for x in training):
        return outcome("UNKNOWN", "TRAINING_OUTSIDE_DECLARED_DOMAIN", "训练扫描超出声明的标定域", summary)

    samples = []
    groups = []
    fit = None
    for index, points in enumerate(rounds, start=1):
        group = [(x, observe(x, f"training/{index}", i)) for i,x in enumerate(points)]
        groups.append(group)
        samples.extend(group)
        fit = _fit(samples)
        row = {"round": index, "observations": [{"x": str(x), "y": str(y)} for x,y in group],
               "cumulative_points": len(samples), "distinct_commands": len({x for x,_ in samples}),
               "fit": None}
        if fit:
            row["fit"] = {"gain": str(fit[0]), "offset": str(fit[1])}
        summary["rounds"].append(row)

    if fit is None:
        x = samples[0][0]
        u = sum(y for _,y in samples) / len(samples)
        witness = {"shared_training_x": str(x), "prediction_at_training_x": str(u),
                   "indistinguishable_fits": [{"gain":"0","offset":str(u)},
                                              {"gain":"1","offset":str(u - x)}]}
        return outcome("UNKNOWN", "NON_IDENTIFIABLE_AFFINE_FIT", "训练扫点无法区分增益与截距",
                       summary, witness)

    summary.update(fit_bias={"gain": str(fit[0] - gain), "offset": str(fit[1] - offset)},
                   assumed_noise={"round_drift": str(declared_drift), "shot": str(declared_shot)})
    domain_low = max(domain[0], min(training))
    domain_high = min(domain[1], max(training))
    failures = []
    unknown_width = False
    any_ood = False
    eligible = 0
    covered = 0
    for i, x in enumerate(holdout):
        actual = latent(x)
        observed = observe(x, "holdout", i)
        row = {"x": str(x), "truth": str(actual), "observation": str(observed)}
        summary["holdout"].append(row)
        if not domain_low <= x <= domain_high:
            row["status"] = "OUT_OF_DOMAIN"
            any_ood = True
            continue
        center, radius = _predict(x, fit, groups, declared_drift, declared_shot)
        error = abs(actual - center)
        row.update(prediction=str(center), noise_bound=str(radius), error=str(error),
                   truth_covered=error <= radius, observed_compatible=
                   abs(observed - center) <= radius + declared_drift + declared_shot)
        eligible += 1
        covered += int(error <= radius)
        if error > tolerance or error > radius or not row["observed_compatible"]:
            row["status"] = "FAIL"
            failures.append(row)
        elif radius > tolerance:
            row["status"] = "UNKNOWN"
            unknown_width = True
        else:
            row["status"] = "PASS"

    summary["finite_truth_coverage"] = {"covered":covered, "eligible":eligible}
    if failures:
        return outcome("FAIL", "VIRTUAL_VALIDATION_REFUTED", "留出点反驳了预测容差或噪声模型", summary, failures[0])
    if any_ood or unknown_width:
        reason = "HOLDOUT_OUT_OF_DOMAIN" if any_ood else "BOUND_TOO_WIDE"
        return outcome("UNKNOWN", reason, "部分留出点超出拟合域或误差上界不足以证实目标", summary)
    return outcome("PASS", "FINITE_VIRTUAL_VALIDATION", "固定合成实例的全部留出点通过核验", summary)
