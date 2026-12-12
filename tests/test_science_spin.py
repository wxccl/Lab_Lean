from copy import deepcopy
from fractions import Fraction
import json

import pytest

from lab.science.numerics import integer_enclosure, pi_interval, threshold_status
from lab.science.spin_exchange import FROZEN, evaluate_spin, integer_certificate


def spec(claim="T1", **kw):
    return {**FROZEN, "claim":claim,"relative_limit_ppm":20_000,**kw}


def test_outward_rounding_and_boundary_policy():
    assert integer_enclosure(Fraction("-0.123"),Fraction("0.123"),100)==(-13,13)
    assert pi_interval()[1]-pi_interval()[0]==Fraction(1,10**18)
    assert threshold_status(18,20,20)=="PASS"
    assert threshold_status(21,22,20)=="FAIL"
    assert threshold_status(20,21,20)=="UNKNOWN"


@pytest.mark.parametrize("claim,verdict,expected",[
    ("T1","PASS",[8534,9467]),("T2","FAIL",[85930,94162]),
])
def test_paper_nominal_finite_domain(tmp_path,claim,verdict,expected):
    result = evaluate_spin(spec(claim),tmp_path)
    assert result["status"]==verdict
    actual = result["actual"]
    assert actual["relative_ppm_range"]==expected and actual["row_count"]==51
    assert result["lean"]["arguments"][:2]==[450,51]
    assert actual["empirical"]=="NOT_RUN"
    assert actual["float_check"]["small_step_max_observable_difference"]<1e-9
    if verdict=="FAIL":
        assert result["witness"]["N"]==450
        assert result["witness"]["relative_ppm"][0]>20_000


@pytest.mark.parametrize("mutate",["inward_round","tail","missing_N"])
def test_certificate_changes_are_detected(tmp_path,mutate):
    good = integer_certificate(1)
    rows = deepcopy(good)
    if mutate=="inward_round":
        rows[0]["finite_1e10"][0] += 1
    elif mutate=="tail":
        rows[0]["norm_upper"] -= 1
    else:
        rows.pop(1)
    (tmp_path/"cert.json").write_text(json.dumps(rows),encoding="utf-8")
    result = evaluate_spin(spec(certificate="cert.json"),tmp_path)
    assert result["reason"]=="CERTIFICATE_MISMATCH"
    assert result["actual"]["evidence_kind"]=="CERTIFICATE_REPLAY"


def test_unavailable_invalid_and_conditional_evidence(tmp_path):
    assert evaluate_spin(spec(certificate="absent.json"),tmp_path)["status"]=="UNKNOWN"
    with pytest.raises(ValueError):
        evaluate_spin(spec(certificate="../escape.json"),tmp_path)
    with pytest.raises(ValueError):
        evaluate_spin(spec(n_min=451),tmp_path)
    assert evaluate_spin(spec("T3"),tmp_path)["reason"]=="CONDITIONAL_REVERSAL"
