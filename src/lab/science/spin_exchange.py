"""Linnemann et al. resonant SU(1,1) nominal reconstruction and a finite-pump comparison.

The rigorous rational calculation trusts the documented analytic matrix and
Taylor bounds. Lean can audit the discrete row coverage and outward interval
decisions independently. It does not certify the physical assumptions.
"""
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from math import ceil, cosh, factorial, isqrt, pi
from pathlib import Path, PurePosixPath

import numpy as np

from lab.contract import read_json

from .numerics import cosh_minus_one_bracket, integer_enclosure, pi_interval, threshold_status


PAPER = "1711.04552v1"
REFERENCE = "https://arxiv.org/pdf/1711.04552v1"
FROZEN = {"paper": PAPER, "gain_hz": 20, "duration_ms": 8,
          "n_min": 450, "n_max": 500}
SCALE = 10**180
ORDER = 900
OBS_SCALE = 10**10
IDEAL_SCALE = 10**12
PPM = 10**6

MODEL = {
    "sector": "F=2 active spin exchange, F=1 preparation/shelving",
    "state": "|k,N-2k,k>, initially k=0",
    "observable": "total side-mode atoms N_up+N_down = 2k",
    "coupling": "(k+1)*sqrt((N-2k)*(N-2k-1)/(N*(N-1)))",
    "approximation": "resonant single spatial mode, finite pump exchange term only, matched initial coupling per N",
    "omitted": ["diagonal spin terms", "dressing residuals", "loss", "readout", "continuous detuning"],
    "paper_locators": ["p.2 postselection 450–500", "p.5 §IV.A nominal 20 Hz",
                       "p.6 Fig.3 8 ms and two-segment phase"],
    "paper_scope": "nominal published parameters, no fit or raw data",
}


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


@lru_cache(maxsize=2)
def _ideal_bracket(steps):
    p_lo, p_hi = pi_interval()
    factor = Fraction(4 * 20 * 8 * steps, 1000)
    return cosh_minus_one_bracket(factor*p_lo, factor*p_hi)


@lru_cache(maxsize=102)
def _bound(n, steps):
    k_max = n//2
    p_lo, p_hi = pi_interval()
    factor = Fraction(2*20*8*steps, 1000)
    a = SCALE * p_lo * factor
    denom = a.denominator**2*n*(n-1)
    links = [
        isqrt((a.numerator**2*(k+1)**2*(n-2*k)*(n-2*k-1))//denom)
        for k in range(k_max)
    ]
    norm = (2*max(links) + SCALE-1)//SCALE
    if norm > 270:
        raise ArithmeticError("有限泵范数超过已审核范围")
    pairs = tuple(zip([0]+links, links+[0]))
    term = [0,SCALE] + [0]*(k_max+1)
    total = term[1:-1]
    for j in range(1, ORDER+1):
        den = j*SCALE
        step = [(l*left-r*right)//den for (l,r),left,right in zip(pairs,term,term[2:])]
        total = [a0+b0 for a0,b0 in zip(total,step)]
        term = [0]+step+[0]
    # Duhamel on skew matrices, integral Taylor remainder, propagated floors.
    perturbation = 2*(factor*(p_hi-p_lo)*k_max + Fraction(1,SCALE))
    truncation = Fraction(norm**(ORDER+1), factorial(ORDER+1))
    rounding = Fraction((k_max+1)*ORDER*3**norm,SCALE)
    state_error = perturbation + truncation + rounding
    error = n*state_error*(2+state_error)
    if error >= Fraction(1,10**11):
        raise ArithmeticError("观测量算术误差未达 10^-11")
    center = Fraction(sum(2*k*y*y for k,y in enumerate(total)), SCALE**2)
    flo, fhi = integer_enclosure(center-error,center+error,OBS_SCALE)
    ilo, ihi = integer_enclosure(*_ideal_bracket(steps),IDEAL_SCALE)
    exact_low = 1 - Fraction(fhi*IDEAL_SCALE,ilo*OBS_SCALE)
    exact_high = 1 - Fraction(flo*IDEAL_SCALE,ihi*OBS_SCALE)
    # Absolute relative deviation. Defined in a nonzero positive reference domain.
    alo = 0 if exact_low <= 0 <= exact_high else min(abs(exact_low),abs(exact_high))
    ahi = max(abs(exact_low),abs(exact_high))
    return (n,steps,norm,flo,fhi,ilo,ihi,*integer_enclosure(alo,ahi,PPM))


def _row(result):
    n,steps,norm,flo,fhi,ilo,ihi,lo,hi = result
    return {"N":n,"steps":steps,"norm_upper":norm,
            "finite_1e10":[flo,fhi],"ideal_1e12":[ilo,ihi],"relative_ppm":[lo,hi]}


def integer_certificate(steps):
    return [_row(_bound(n,steps)) for n in range(450,501)]


def _complex_solver(n, steps, max_step_norm):
    """Independent numerical route on the complex Hermitian basis."""
    k = np.arange(n//2+1,dtype=np.float64)
    pool = n-2*k[:-1]
    weights = ((k[:-1]+1)*np.sqrt(pool*(pool-1)/(n*(n-1)))).astype(np.complex128)
    if weights[0] != 1:
        raise ArithmeticError("有限泵矩阵未匹配初始耦合")
    state = np.zeros(len(k),dtype=np.complex128)
    state[0] = 1
    # Restart a small Taylor step repeatedly in the complex basis.
    # Each subdivision has norm no larger than max_step_norm.
    for sign in steps:
        x = sign * 2*pi*20*8/1000
        splits = ceil(abs(x)*2*weights.real.max()/max_step_norm)
        offdiag = -1j*x*weights/splits
        for _ in range(splits):
            term = state.copy()
            for order in range(1, 13):
                nxt = np.empty_like(term)
                nxt[1:] = offdiag*term[:-1]
                nxt[0] = 0
                nxt[:-1] += offdiag*term[1:]
                term = nxt/order
                state += term
    return float(2*k @ np.abs(state)**2), float(abs(np.linalg.norm(state)-1))


@lru_cache(maxsize=2)
def _spectrum(n):
    indices = np.arange(n//2,dtype=np.float64)
    pump = n-2*indices
    links = (indices+1)*np.sqrt(pump*(pump-1)/(n*(n-1)))
    return np.linalg.eigh(np.diag(links,k=1) + np.diag(links,k=-1))


def _spectral_population(n, steps):
    values, vectors = _spectrum(n)
    state = vectors @ (np.exp(-1j * 2*pi*20*8*steps/1000 * values) * vectors[0,:])
    return float(2*np.arange(len(state)) @ np.abs(state)**2)


def _certificate_input(root, relative):
    if not isinstance(relative,str) or not relative or "\\" in relative or ":" in relative:
        raise ValueError("证书必须为项目中的 JSON 相对路径")
    path = PurePosixPath(relative)
    if path.is_absolute() or ".." in path.parts or path.suffix != ".json":
        raise ValueError("证书路径越界或后缀无效")
    real = root
    for part in path.parts:
        real = real/part
        if real.is_symlink() or getattr(real,"is_junction",lambda:False)():
            raise ValueError("证书路径不能经过链接")
    return read_json(real)


def evaluate_spin(spec, root: Path):
    """Check the fixed paper case, exact row coverage, and a separate simulation."""
    if not isinstance(spec,dict) or set(spec)-set(FROZEN)-{"claim","relative_limit_ppm","certificate"}:
        raise ValueError("Spinmixing 输入字段无效")
    if _canonical({k:spec.get(k) for k in FROZEN}) != _canonical(FROZEN):
        raise ValueError("本证书只支持该论文的名义 20 Hz、8 ms、N=450–500 整数格")
    claim = spec.get("claim")
    limit = spec.get("relative_limit_ppm")
    if claim not in ("T1","T2","T3") or type(limit) is not int or not 0 <= limit <= PPM:
        raise ValueError("需要 T1、T2 或 T3，以及非负整数 ppm 容差")
    actual = {"paper":REFERENCE,"claim":claim,"model":MODEL,"model_input":dict(FROZEN),
              "spec_sha256":hashlib.sha256(_canonical(spec).encode("utf-8")).hexdigest(),
              "empirical":"NOT_RUN"}
    if claim == "T3":
        if "certificate" in spec:
            raise ValueError("T3 属于严格反号命题，无非零相对偏差证书")
        floor, norm_error = _complex_solver(500,(1,-1),0.45)
        actual.update({"kind":"NUMERIC_CROSSCHECK","finite_atoms":floor,"norm_error":norm_error,
                       "scope":"N=500 数值抽查；假设第二段生成元恰为第一段负值"})
        return dict(status="UNKNOWN",reason="CONDITIONAL_REVERSAL",
                    message="严格反号模型有逆传播恒等式；本项只重放数值抽查，不签发相对误差界",
                    actual=actual,witness=None)

    steps = 1 if claim=="T1" else 2
    rows = integer_certificate(steps)
    digest = hashlib.sha256(_canonical(rows).encode("utf-8")).hexdigest()
    actual.update({"certificate_sha256":digest,"population_scope":"两侧模总原子数",
                   "threshold_ppm":limit,"rows":rows,"row_count":len(rows),
                   "finite_error_atoms_upper":"1/100000000000",
                   "evidence_kind":"RATIONAL_BOUND",
                   "relative_ppm_range":[min(r["relative_ppm"][0] for r in rows),
                                         max(r["relative_ppm"][1] for r in rows)]})
    if "certificate" in spec:
        try:
            supplied = _certificate_input(Path(root),spec["certificate"])
        except FileNotFoundError:
            return dict(status="UNKNOWN",reason="CERTIFICATE_MISSING",
                        message="缺少已明确指定的证书文件",actual=actual,witness=None)
        if not isinstance(supplied,list):
            raise ValueError("证书必须是有限行数组")
        if _canonical(supplied) != _canonical(rows):
            actual["evidence_kind"] = "CERTIFICATE_REPLAY"
            return dict(status="FAIL",reason="CERTIFICATE_MISMATCH",
                        message="输入证书与独立重算不一致；此次失败只针对该证书",
                        actual=actual,witness={"certificate":spec["certificate"],
                                                "expected_canonical_sha256":digest})

    bounds_outside = []
    unresolved = []
    max_agreement = 0.0
    max_norm = 0.0
    numeric = []
    for r in rows:
        n = r["N"]
        a, e0 = _complex_solver(n,(1,)*steps,0.45)
        b, e1 = _complex_solver(n,(1,)*steps,0.70)
        difference = abs(a-b)
        max_agreement = max(max_agreement,difference)
        max_norm = max(max_norm,e0,e1)
        flo,fhi = r["finite_1e10"]
        if difference > 1e-9 or max(e0,e1) > 1e-11 or not flo/OBS_SCALE-1e-10 <= a <= fhi/OBS_SCALE+1e-10:
            return dict(status="UNKNOWN",reason="SOLVER_DISAGREEMENT",
                        message="浮点交叉验证与证书中心不一致，需复核模拟",
                        actual=actual,witness={"N":n,"numeric":[a,b],"certificate":r})
        if n in (450,500):
            spectral = _spectral_population(n,steps)
            if abs(spectral-a) > 1e-9:
                return dict(status="UNKNOWN",reason="SPECTRAL_DISAGREEMENT",
                            message="矩阵谱分解和分步传播不一致",actual=actual,
                            witness={"N":n,"spectral_atoms":spectral,"stepped_atoms":a})
            numeric.append({"N":n,"finite_atoms":a,"spectral_atoms":spectral,
                            "undepleted_atoms":cosh(4*pi*20*8*steps/1000)-1})
        lo,hi = r["relative_ppm"]
        status = threshold_status(lo,hi,limit)
        if status=="FAIL":
            bounds_outside.append(r)
        elif status=="UNKNOWN":
            unresolved.append(r)

    actual.update({"float_check":{"small_step_max_observable_difference":max_agreement,
                                  "max_state_norm_error":max_norm,"examples":numeric,
                                  "precision":"float64 validation only"},
                   "counterexample_count":len(bounds_outside),
                   "unresolved_count":len(unresolved)})
    def lean_row(r):
        return [r["N"],*r["finite_1e10"],*r["ideal_1e12"],*r["relative_ppm"]]

    lean_rows = [lean_row(r) for r in rows]
    if bounds_outside:
        witness = bounds_outside[0]
        # Prove all rows exceed when possible, otherwise isolate a particular
        # counterexample to the claimed full-domain upper bound.
        full = len(bounds_outside)==len(rows)
        counter_rows = lean_rows if full else [lean_row(witness)]
        lean = {"template":"Certificates.lean","declaration":"LabLean.Certificates.RelativeRow",
                "arguments":[counter_rows[0][0],len(counter_rows),limit+1,
                             max(r[-1] for r in counter_rows)],"rows":counter_rows}
        return dict(status="FAIL",reason="ENCLOSURE_ABOVE_TOLERANCE",
                    message="严格偏差下界超过阈值；反驳此近似比较命题",
                    actual=actual,witness=witness,lean=lean)
    if unresolved:
        return dict(status="UNKNOWN",reason="ENCLOSURE_STRADDLES_TOLERANCE",
                    message="当前误差包络跨过阈值",actual=actual,witness=unresolved[0])
    return dict(status="PASS",reason="FINITE_GRID_CERTIFIED",
                message="所有 51 个整数原子数的严格偏差上界满足容差",
                actual=actual,witness=None,
                lean={"template":"Certificates.lean","declaration":"LabLean.Certificates.RelativeRow",
                      "arguments":[450,51,0,limit],"rows":lean_rows})
