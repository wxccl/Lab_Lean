"""Finite, source-independent Rabi and Ramsey model comparisons."""

import cmath
from fractions import Fraction
import math
import re

import numpy as np


_RATIONAL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[0-9]+)")
_MAX_MAGNITUDE = 10**9
_MAX_CYCLES = 10**6
_MAX_SEGMENTS = 256


def _rat(value, name):
    if type(value) is int and abs(value) <= _MAX_MAGNITUDE:
        return Fraction(value)
    if isinstance(value, str) and len(value) <= 48 and _RATIONAL.fullmatch(value):
        try:
            quantity = Fraction(value)
        except ZeroDivisionError as exc:
            raise ValueError(f"{name} 分母为零") from exc
        if abs(quantity) <= _MAX_MAGNITUDE and quantity.denominator <= 10**12:
            return quantity
    raise ValueError(f"{name} 需要明确单位下的有界整数或有理数字符串")


def _limited(obj, allowed, label):
    if not isinstance(obj, dict) or set(obj) - set(allowed.split()):
        raise ValueError(f"{label} 的数据结构或字段无效")


def _proof(declaration, arguments, negated=False):
    return {"template":"Drive.lean", "declaration":f"LabLean.Drive.{declaration}",
            "arguments":list(arguments), "negated":negated}


def _result(status, reason, message, *, actual=None, witness=None, lean=None):
    result = {"status":status, "reason":reason, "message":message, "actual":actual,
              "witness":witness}
    if lean:
        result["lean"] = lean
    return result


def _comparison(*, analytic, matrix, norm, tolerance, assumptions):
    return {"analytic_probability":analytic, "matrix_probability":matrix,
            "abs_difference":abs(analytic-matrix), "norm_error":abs(norm-1.0),
            "tolerance":str(tolerance), "assumptions":assumptions,
            "evidence_scope":"FLOAT_POINT_REFERENCE_COMPARISON"}


def _finish(actual, tolerance, lean):
    # Matrix and analytic outputs are numerical witnesses concerning these
    # specific implementations, under the declared numerical tolerance.
    if max(actual["abs_difference"], actual["norm_error"]) > float(tolerance):
        return _result("FAIL","NUMERIC_DISAGREEMENT","此输入的数值参考路径或归一化检查超差",
                       actual=actual,
                       witness={k:actual[k] for k in ("analytic_probability","matrix_probability",
                                                    "abs_difference","norm_error","tolerance")},
                       lean=lean)
    return _result("PASS","NUMERIC_AGREEMENT","两条数值路径在给定输入和容差内一致",
                   actual=actual,lean=lean)


def _rabi(spec, tolerance):
    drive = _rat(spec.get("drive_hz"),"drive_hz")
    detuning = _rat(spec.get("detuning_hz"),"detuning_hz")
    time = _rat(spec.get("duration_s"),"duration_s")
    if min(drive,time) < 0:
        raise ValueError("驱动幅值和作用时长需要非负")
    angular_square = drive*drive + detuning*detuning
    exposure = angular_square * time*time
    if exposure > _MAX_CYCLES**2:
        return _result("UNKNOWN","ARGUMENT_RANGE","旋转角超出已验收的数值比较范围")
    if angular_square:
        analytic = float(drive*drive/angular_square) * math.sin(
            math.pi * math.sqrt(float(exposure)))**2
    else:
        analytic = 0.0
    # Construct H/h independently. Eigenvalues are cycles per second.
    generator = 0.5 * np.array([[float(detuning),float(drive)],
                                [float(drive),-float(detuning)]])
    eigenvalues, eigenvectors = np.linalg.eigh(generator)
    phases = np.exp(-2j * math.pi * float(time) * eigenvalues)
    start_state = np.array([1.0,0.0])
    final = eigenvectors @ (phases * (eigenvectors.conj().T @ start_state))
    actual = _comparison(analytic=analytic,matrix=float(abs(final[1])**2),
                         norm=float(np.vdot(final,final).real),tolerance=tolerance,
                         assumptions=["closed_two_level","rectangular_pulse","fixed_axis",
                                      "constant_detuning","initial_sigma_z_plus"])
    actual.update(drive_hz=str(drive),detuning_hz=str(detuning),duration_s=str(time),
                  exposure_turns_squared=str(exposure),
                  generator="H/h=(drive_hz*sigma_x+detuning_hz*sigma_z)/2",
                  observable="final_sigma_z_minus_population")
    args = [integer for q in (drive,time,detuning,exposure)
            for integer in (q.numerator,q.denominator)]
    proof = _proof("RabiExposure", args)
    if "reported_probability" in spec:
        reported = _rat(spec["reported_probability"], "reported_probability")
        if not 0 <= reported <= 1:
            raise ValueError("布居概率必须在 [0,1] 内")
        if abs(float(reported) - analytic) > float(tolerance):
            missing_tau = (float(drive*drive/angular_square) * math.sin(math.sqrt(float(exposure))/2)**2
                           if angular_square else 0.0)
            witness = {"reported": str(reported), "reference": analytic, "hz_as_rad_s": missing_tau,
                       "consistent_with_missing_2pi": abs(float(reported)-missing_tau) <= float(tolerance)}
            return _result("FAIL", "POPULATION_MISMATCH", "布居超差，核对角频率 ω = 2π f",
                           actual=actual, witness=witness, lean=proof)
    return _finish(actual,tolerance,proof)


def _kick(phase):
    angle = math.tau * float(phase % 1)
    c = math.sqrt(0.5)
    z = cmath.exp(1j * angle)
    return c * np.array([[1, -1j*z.conjugate()],[-1j*z,1]],dtype=complex)


def _segment(segment, index):
    _limited(segment,"kind duration_s detuning_hz reference reset_turns",f"segments[{index}]")
    kind = segment.get("kind")
    if kind not in ("free","wait"):
        raise ValueError(f"segments[{index}] 的类型需为 free 或 wait")
    mode = segment.get("reference", "continuous" if kind=="free" else None)
    if mode not in ("continuous","reset",None):
        raise ValueError(f"segments[{index}] 的参考模式无效")
    if "reset_turns" in segment and mode!="reset":
        raise ValueError(f"segments[{index}] 只能在 reset 模式给出绝对参考偏移")
    missing = [key for key in ("duration_s","detuning_hz") if segment.get(key) is None]
    if mode is None:
        missing.append("reference")
    if mode=="reset" and segment.get("reset_turns") is None:
        missing.append("reset_turns")
    if missing:
        return None, None, missing
    t = _rat(segment["duration_s"],f"segments[{index}].duration_s")
    if t < 0:
        raise ValueError(f"segments[{index}] 时长不能为负")
    integral = t * _rat(segment["detuning_hz"],f"segments[{index}].detuning_hz")
    reset = _rat(segment["reset_turns"],"reset_turns") if mode=="reset" else None
    return integral, reset, []


def _ramsey(spec, tolerance):
    p1 = _rat(spec.get("phase1_turns"),"phase1_turns")
    p2 = _rat(spec.get("phase2_turns"),"phase2_turns")
    segments = spec.get("segments")
    if not isinstance(segments,list) or len(segments)>_MAX_SEGMENTS:
        raise ValueError("segments 必须是有界列表")
    expected_explicit = "expected_phase_turns" in spec
    expected = _rat(spec["expected_phase_turns"],"expected_phase_turns") if expected_explicit else None
    intervals = []
    reference = Fraction(0)
    for index, segment in enumerate(segments):
        interval, reset, missing = _segment(segment,index)
        if missing:
            return _result("UNKNOWN","PHASE_INPUT_MISSING","无法确定自由演化或 WAIT 的相位",
                           actual={"segment":index,"missing":missing})
        if abs(interval)>_MAX_CYCLES:
            return _result("UNKNOWN","ARGUMENT_RANGE","单段自由相位超出模型范围",
                           actual={"segment":index})
        if reset is not None:
            reference = reset
        intervals.append(interval)
    atom = sum(intervals,Fraction(0))
    if atom.denominator.bit_length()>512:
        return _result("UNKNOWN","COMMON_DENOMINATOR_LIMIT","精确相位公分母超出核验上限")
    phase = (p2 + reference - p1 - atom) % 1
    if expected is None:
        expected = phase
    # Free propagation uses each segment's diagonal unitary separately. The
    # drive's last reset is an absolute reference offset for the second kick.
    state = _kick(p1) @ np.array([1.0,0.0])
    for integral in intervals:
        # Relative phases are modulo one turn. A lost common sign has no
        # effect on measured probabilities in this closed two-level model.
        a = math.pi * float(integral%1)
        state = np.array([cmath.exp(-1j*a),cmath.exp(1j*a)]) * state
    state = _kick(p2+reference) @ state
    actual = _comparison(analytic=(1+math.cos(math.tau*float(phase)))/2,
                         matrix=float(abs(state[1])**2),norm=float(np.vdot(state,state).real),
                         tolerance=tolerance,assumptions=["closed_two_level","ideal_pi_over_two_kicks",
                         "piecewise_constant_detuning","last_reset_sets_final_reference",
                         "initial_sigma_z_plus"])
    actual.update(effective_phase_turns=str(phase),atomic_phase_turns=str(atom),
                  integrated_segments_turns=[str(x) for x in intervals],
                  final_reference_turns=str(reference),expected_phase_turns=str(expected%1),
                  explicit_phase_target=expected_explicit,
                  phase_relation="phase2 + final_reference - phase1 - atomic_integral (mod 1)",
                  observable="final_sigma_z_minus_population")
    # Lean receives a common denominator. Reduce cyclic phases before
    # expanding to avoid burying a small exact claim behind large offsets.
    normalized = [q%1 for q in (atom,p1,p2,reference,expected)]
    denominator = math.lcm(*(q.denominator for q in normalized))
    if denominator.bit_length()>512:
        return _result("UNKNOWN","COMMON_DENOMINATOR_LIMIT","精确相位公分母超出核验上限",actual=actual)
    args = [denominator,*(int(q*denominator) for q in normalized)]
    wrong_phase = phase != expected%1
    lean = _proof("PhaseAgreement",args,negated=wrong_phase)
    if wrong_phase:
        return _result("FAIL","PHASE_MISMATCH","精确相位与给定目标不同",
                       actual=actual,witness={"expected_turns":str(expected%1),
                                             "actual_turns":str(phase)},lean=lean)
    return _finish(actual,tolerance,lean)


def evaluate_drive(kind, spec):
    """Validate a single Rabi or Ramsey point and emit exact proof inputs."""
    if kind=="rabi":
        keys = "drive_hz detuning_hz duration_s tolerance reported_probability"
    elif kind=="ramsey":
        keys = "phase1_turns phase2_turns segments expected_phase_turns tolerance"
    else:
        raise ValueError("驱动模型未受支持")
    _limited(spec,keys,kind)
    tolerance = _rat(spec.get("tolerance","1/1000000000000"),"tolerance")
    if not 0 < tolerance <= Fraction(1,10000):
        raise ValueError("数值比较容差需要在 (0, 1e-4] 内")
    return _rabi(spec,tolerance) if kind=="rabi" else _ramsey(spec,tolerance)
