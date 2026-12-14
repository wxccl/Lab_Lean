"""Bounded four-mode model of pair exchange and four ideal microwave pulses."""
import cmath
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, cos, factorial, pi, sin, sqrt
import re

import numpy as np


MODES = ("P", "S", "H", "A")
PAIR_ORDER = (
    ("MW1", "S", "A"),
    ("MW2", "A", "H"),
    ("MW3", "P", "A"),
    ("MW4", "A", "S"),
)
MAX_ATOMS = 8
TOL = 2e-11
_RATIONAL = re.compile(r"[+-]?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?")


class UnsupportedGPS(ValueError):
    """A well-described operation falls outside the idealized model."""


def _rational(value, field):
    if type(value) is int or isinstance(value, Fraction):
        exact = Fraction(value)
    elif isinstance(value, str) and len(value) <= 64 and _RATIONAL.fullmatch(value):
        exact = Fraction(value)
    else:
        raise ValueError(f"{field} 需要明确单位的整数或有理数")
    if abs(exact) > 10**4 or exact.denominator > 10**12:
        raise ValueError(f"{field} 超出支持的数值域")
    return exact


def _spin_action(total, action, phase, route):
    """Initial F=1 prepared state in a fixed-N, zero-magnetization pair ladder."""
    links = np.array([(k + 1)*sqrt((total - 2*k)*(total - 2*k - 1)/
                                   (total*(total - 1))) for k in range(total//2)])
    generator = np.diag(links, 1) + np.diag(links, -1)
    size = total//2 + 1
    if route == "matrix":
        values, vectors = np.linalg.eigh(generator)
        state = vectors @ (np.exp(-1j*action*values)*vectors[0, :])
    elif total in (2, 3):
        state = np.array([cos(action), -1j*sin(action)])
    else:
        # Independently propagate the nearest-neighbour ladder, with short steps.
        segments = max(1, int(8*abs(action)*max(links)) + 1)
        state = np.zeros(size, dtype=complex)
        state[0] = 1
        for _ in range(segments):
            term = state.copy()
            for order in range(1, 19):
                change = np.zeros(size, dtype=complex)
                change[1:] += links*term[:-1]
                change[:-1] += links*term[1:]
                term = (-1j*action/(segments*order))*change
                state += term
    return {(total - 2*k, k, k, 0): complex(amplitude)*cmath.exp(1j*k*phase)
            for k, amplitude in enumerate(state)}


@lru_cache(maxsize=32)
def _pair_block(total):
    links = [sqrt((total - i)*(i + 1)) for i in range(total)]
    return np.linalg.eigh(np.diag(links, 1) + np.diag(links, -1))


def _rotate_matrix(state, ia, ib, angle, phase):
    blocks = defaultdict(dict)
    for occupation, amplitude in state.items():
        key = tuple(n if i not in (ia, ib) else -1 for i, n in enumerate(occupation))
        total = occupation[ia] + occupation[ib]
        blocks[key, total][occupation[ib]] = amplitude
    result = {}
    for (key, total), entries in blocks.items():
        values, vectors = _pair_block(total)
        phases = np.exp(1j*phase*np.arange(total + 1))
        initial = np.array([entries.get(j, 0) for j in range(total + 1)])
        final = phases*(vectors @ (np.exp(-1j*angle*values)*
                                  (vectors.T @ (initial*phases.conjugate()))))
        for j, amplitude in enumerate(final):
            occupation = list(key)
            occupation[ia], occupation[ib] = total - j, j
            result[tuple(occupation)] = complex(amplitude)
    return result


def _rotate_occupation(state, ia, ib, angle, phase):
    """Expand creation operators by binomial coefficients, independently of eigensystems."""
    diagonal = cos(angle)
    trans_ab = -1j*sin(angle)*cmath.exp(1j*phase)
    trans_ba = -1j*sin(angle)*cmath.exp(-1j*phase)
    result = defaultdict(complex)
    for occupation, amplitude in state.items():
        x, y = occupation[ia], occupation[ib]
        for from_a in range(x + 1):
            for from_b in range(y + 1):
                j = from_a + y - from_b
                i = x + y - j
                out = list(occupation)
                out[ia], out[ib] = i, j
                multiplier = (comb(x, from_a)*comb(y, from_b)*
                              sqrt(factorial(i)*factorial(j)/(factorial(x)*factorial(y))))
                result[tuple(out)] += (amplitude*multiplier*trans_ab**from_a*
                    trans_ba**from_b*diagonal**(x + y - from_a - from_b))
    return dict(result)


def _moments(state, label):
    weights = [(occupancy, abs(amplitude)**2) for occupancy, amplitude in state.items()]
    norm = sum(weight for _, weight in weights)
    return {"stage":label,"norm":norm,
            "mean":{mode:sum(key[i]*weight for key,weight in weights)
                    for i,mode in enumerate(MODES)},
            "pump_second_moment":sum(key[0]**2*weight for key,weight in weights)}


def _angles(row):
    if not isinstance(row,dict):
        raise ValueError("作用段必须是对象")
    if (row.get("shape","square") not in ("square","ideal_rotation")
            or any(name in row and (row[name] is None or _rational(row[name],name)!=0)
                   for name in ("detuning_hz","crosstalk","leakage"))):
        raise UnsupportedGPS("成形脉冲、失谐或非零串扰不在理想旋转模型内")
    angle = _rational(row.get("angle_turns"),"angle_turns")
    phase = _rational(row.get("phase_turns"),"phase_turns")
    return pi*float(angle % 2), 2*pi*float(phase % 1)


def _clear_sectors(state):
    sectors = defaultdict(dict)
    for key, amplitude in state.items():
        sectors[key[3]][key] = amplitude
    return sectors


def coupling_scope(preparation):
    target = preparation.get("manifold")
    origin = preparation.get("coupling_manifold", target)
    if target != "F1" or origin != target:
        return {"status": "UNKNOWN", "source": origin, "target": target,
                "missing": ["local_exchange_model", "local_calibration"]}
    return {"status": "PASS", "scope": "manifold agreement only"}


def simulate_gps(preparation, pulses, readout=None, *, route="matrix"):
    """Return conditional-readout-ready joint probabilities for a declared model."""
    if route not in {"matrix","occupation"}:
        raise ValueError("未知传播路径")
    if not isinstance(preparation,dict):
        raise ValueError("准备段必须是对象")
    if preparation.get("manifold") != "F1":
        raise UnsupportedGPS("GPS 准备模型限定 F=1 交换")
    if coupling_scope(preparation)["status"] != "PASS":
        raise UnsupportedGPS("异流形耦合缺少 F=1 本地交换模型与标定，不能直接移用")
    total = preparation.get("total_atoms")
    if type(total) is not int or total < 2:
        raise ValueError("总粒子数需为 2 或以上的整数")
    if total > MAX_ATOMS:
        raise UnsupportedGPS("有限泵模型超过本版完整占据空间")
    action = _rational(preparation.get("exchange_action_rad"),"exchange_action_rad")
    if abs(action)>8:
        raise UnsupportedGPS("交换积分超出数值基准范围")
    phase = _rational(preparation.get("coupling_phase_turns"),"coupling_phase_turns")
    if not isinstance(pulses,list) or len(pulses)!=len(PAIR_ORDER):
        raise ValueError("需要四个顺序微波作用段")
    state = _spin_action(total,float(action),2*pi*float(phase % 1),route)
    progress = [_moments(state,"spinmixing")]
    rotate = _rotate_matrix if route=="matrix" else _rotate_occupation
    last_end = None
    for row,(name,a,b) in zip(pulses,PAIR_ORDER):
        if not isinstance(row,dict):
            raise ValueError("微波段必须是对象")
        if row.get("id")!=name:
            raise UnsupportedGPS("微波段顺序不受支持")
        if "modes" in row and row["modes"] not in ([a,b],(a,b)):
            raise UnsupportedGPS("微波段跃迁与冻结模型不符")
        if "start_tick" in row or "end_tick" in row:
            start,end = row.get("start_tick"),row.get("end_tick")
            if type(start) is not int or type(end) is not int or not 0<=start<end:
                raise ValueError("微波时间窗必须是正长度的整数 tick 区间")
            if last_end is not None and start<last_end:
                raise UnsupportedGPS("重叠微波段需要同时传播生成元")
            last_end = end
        state = rotate(state,MODES.index(a),MODES.index(b),*_angles(row))
        progress.append(_moments(state,name))
    # The discarded A occupation labels mutually incoherent sectors. Preserve
    # each sector's weight and its internal amplitudes through the readout.
    sectors = _clear_sectors(state)
    f2 = {aux:sum(abs(amplitude)**2 for amplitude in sector.values())
          for aux,sector in sectors.items()}
    if readout is not None:
        angle, phase = _angles(readout)
        if "modes" in readout and readout["modes"] not in (["P","S"],("P","S")):
            raise UnsupportedGPS("有限旋转读出仅支持 P→S")
        state = {}
        for sector in sectors.values():
            state.update(rotate(sector,MODES.index("P"),MODES.index("S"),angle,phase))
        progress.append(_moments(state,"readout"))
    joint = defaultdict(float)
    for (_,signal,herald,_),amplitude in state.items():
        weight = abs(amplitude)**2
        joint[herald,signal] += weight
    if (any(abs(row["norm"]-1)>TOL or abs(sum(row["mean"].values())-total)>total*TOL
            for row in progress) or
            abs(sum(joint.values())-1)>TOL):
        raise ArithmeticError("传播归一化或总粒子数超出本版数值容差")
    return {
        "joint":[{"H":herald,"S":signal,"p":weight}
                 for (herald,signal),weight in sorted(joint.items())],
        "steps":progress,
        "pump_before_mw3":progress[2]["mean"]["P"],
        "cleared_f2_population":[{"A":number,"p":weight}
                                 for number,weight in sorted(f2.items())],
        "route":route,
        "mode_order":list(MODES),
        "evidence_scope":"bounded Fock model, two numerical implementations",
    }
