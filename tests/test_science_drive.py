from fractions import Fraction
import math

import pytest

from lab.science.drive import evaluate_drive


def test_detuned_rabi_checks_population_and_exact_square():
    result = evaluate_drive("rabi", {"drive_hz":300,"detuning_hz":-400,"duration_s":"1/2000"})
    assert result["status"]=="PASS"
    assert result["actual"]["analytic_probability"] == pytest.approx(0.18)
    assert result["actual"]["matrix_probability"] == pytest.approx(0.18)
    assert result["actual"]["exposure_turns_squared"] == "1/16"
    assert result["lean"]["arguments"] == [300,1,1,2000,-400,1,1,16]


@pytest.mark.parametrize("drive,detuning,time,expected", [(0,0,0,0), (0,800,"1/2",0),
                                                         (300,0,"1/600",1)])
def test_rabi_limits(drive,detuning,time,expected):
    result = evaluate_drive("rabi", {"drive_hz":drive,"detuning_hz":detuning,"duration_s":time})
    assert result["status"]=="PASS"
    assert result["actual"]["matrix_probability"]==pytest.approx(expected,abs=1e-12)


def ramsey(expected="3/20"):
    return {"phase1_turns":0,"phase2_turns":"1/4", "expected_phase_turns":expected,
            "segments":[{"kind":"free","duration_s":"1/10","detuning_hz":1}]}


@pytest.mark.parametrize("expect,status,negated",[("3/20","PASS",False),
    ("23/20","PASS",False),("7/20","FAIL",True)])
def test_ramsey_phase_target_is_exact_and_asymmetric(expect,status,negated):
    report = evaluate_drive("ramsey",ramsey(expect))
    assert report["status"]==status
    assert report["lean"]["negated"] is negated
    expected_prob = (1+math.cos(3*math.pi/10))/2
    assert report["actual"]["matrix_probability"] == pytest.approx(expected_prob)
    if negated:
        assert report["witness"] == {"expected_turns":"7/20","actual_turns":"3/20"}


def test_wait_reset_preserves_atomic_phase():
    spec = ramsey("9/20")
    spec["segments"] += [{"kind":"wait","duration_s":"1/5","detuning_hz":1,
                         "reference":"reset","reset_turns":"1/2"}]
    result = evaluate_drive("ramsey",spec)
    assert result["status"]=="PASS"
    assert result["actual"]["atomic_phase_turns"] == "3/10"
    assert result["actual"]["effective_phase_turns"] == "9/20"


def test_unknown_wait_and_bad_units_have_distinct_results():
    spec = ramsey()
    spec["segments"] += [{"kind":"wait","duration_s":None,"detuning_hz":1}]
    result = evaluate_drive("ramsey",spec)
    assert result["status"]=="UNKNOWN"
    assert result["actual"]["missing"]==["duration_s","reference"]
    with pytest.raises(ValueError):
        evaluate_drive("rabi",{"drive_hz":100,"detuning_hz":0,"duration_s":"5 ms"})


def test_non_symmetrical_phase_and_signed_detuning_different():
    spec = ramsey()
    spec["segments"][0]["detuning_hz"] = -1
    report = evaluate_drive("ramsey",spec)
    assert report["status"]=="FAIL"
    assert Fraction(report["witness"]["actual_turns"])==Fraction(7,20)
    assert report["actual"]["matrix_probability"]<0.5
