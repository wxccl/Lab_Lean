"""Independent test vectors for instrument and virtual calibration evidence."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

import pytest

from lab.science.calibration import _fit, _predict, evaluate_calibration
from lab.science.control import evaluate_control


ROOT = Path(__file__).resolve().parents[1] / "examples" / "science"


def load_case(name):
    return json.loads((ROOT / f"{name}.json").read_text(encoding="utf-8"))["spec"]


def test_shared_latent_cancels_and_distinct_sources_have_an_exact_witness():
    pos = evaluate_control(load_case("control"))
    assert pos["status"] == "PASS"
    assert pos["actual"]["radius"] == "1/500"
    assert pos["actual"]["enclosure"] == ["249/500", "251/500"]
    neg = evaluate_control(load_case("control-drift-counterexample"))
    witness = neg["witness"]
    assert neg["status"] == "FAIL"
    computed = (Fraction(1, 2) + Fraction(witness["latents"]["shared_lo"], 100)
                - Fraction(witness["latents"]["other_lo"], 100) + Fraction(witness["residual"]))
    assert computed == Fraction(witness["output"]) == Fraction(239, 500)
    assert computed < Fraction(49, 100)


@pytest.mark.parametrize("part,key,value,reason", [
    ("request","window",[20,81],"CALIBRATION_EXPIRED"),
    ("request","revision","r8","CALIBRATION_SCOPE_MISMATCH"),
    ("request","mode","other-path","CALIBRATION_SCOPE_MISMATCH"),
    ("request","shape","raised-cosine","MODEL_OUTSIDE_SCOPE"),
    ("request","detuning_hz",1,"MODEL_OUTSIDE_SCOPE"),
    ("request","command",21,"COMMAND_OUTSIDE_CALIBRATION"),
    ("request","command_unit","V","COMMAND_UNIT_MISMATCH"),
])
def test_outside_calibration_or_physical_model_is_unknown(part,key,value,reason):
    spec = load_case("control")
    spec[part][key] = value
    result = evaluate_control(spec)
    assert (result["status"], result["reason"]) == ("UNKNOWN", reason)


def test_inverse_signed_gain_matches_independent_forward_grid():
    spec = load_case("control")
    spec["transfer"].update(gain="-1/20", offset=1)
    spec["request"].pop("command")
    spec["request"]["target"] = ["3/10", "7/10"]
    computed = evaluate_control(spec)
    commands = computed["actual"]["feasible_commands"]
    assert commands == {"first":"7","last":"13","step":"1","count":7}
    passed = []
    for command in range(21):
        probe = deepcopy(spec)
        probe["request"]["command"] = command
        if evaluate_control(probe)["status"] == "PASS":
            passed.append(command)
    assert passed == list(range(7,14))
    spec["request"]["require_unique"] = True
    result = evaluate_control(spec)
    assert (result["status"],result["reason"]) == ("UNKNOWN","INVERSE_NOT_UNIQUE")
    spec["request"]["target"] = ["61/100","62/100"]
    assert evaluate_control(spec)["reason"] == "NO_ROBUST_GRID_COMMAND"


def test_fractional_command_must_land_on_the_voltage_grid():
    spec = load_case("control")
    spec["transfer"].update(command_unit="V", command_step="1/8")
    spec["request"]["command"] = "1001/100"
    assert evaluate_control(spec)["reason"] == "COMMAND_OFF_GRID"


def test_affine_truth_and_holdout_replay_are_deterministic():
    spec = load_case("virtual-calibration")
    result = evaluate_calibration(spec)
    assert result == evaluate_calibration(spec)
    evidence = result["actual"]
    assert result["status"] == "PASS"
    assert evidence["source"] == "SIMULATED"
    assert evidence["finite_truth_coverage"] == {"covered":2,"eligible":2}
    assert all(row["truth_covered"] for row in evidence["holdout"])
    altered_holdout = deepcopy(spec)
    altered_holdout["holdout"] = ["5/2"]
    assert evaluate_calibration(altered_holdout)["actual"]["rounds"] == evidence["rounds"]


def test_misspecified_truth_outside_prediction_has_a_heldout_witness():
    result = evaluate_calibration(load_case("virtual-calibration-misspecified"))
    witness = result["witness"]
    assert result["reason"] == "VIRTUAL_VALIDATION_REFUTED"
    assert Fraction(witness["truth"]) == Fraction(29,15)
    assert abs(Fraction(witness["truth"]) - Fraction(witness["prediction"])) > Fraction(witness["noise_bound"])


def test_equal_training_coordinates_leave_two_indistinguishable_fits():
    spec = load_case("virtual-calibration")
    spec["rounds"] = [[0,0], [0,0]]
    report = evaluate_calibration(spec)
    witness = report["witness"]
    assert report["reason"] == "NON_IDENTIFIABLE_AFFINE_FIT"
    first, second = witness["indistinguishable_fits"]
    assert first["gain"] != second["gain"]
    p = Fraction(witness["shared_training_x"])
    assert Fraction(first["gain"])*p + Fraction(first["offset"]) == (
        Fraction(second["gain"])*p + Fraction(second["offset"]))


def test_holdout_out_of_domain_and_leakage_are_handled_separately():
    spec = load_case("virtual-calibration")
    spec["holdout"] = [5]
    assert evaluate_calibration(spec)["reason"] == "HOLDOUT_OUT_OF_DOMAIN"
    spec["holdout"] = [1]
    with pytest.raises(ValueError,match="留出"):
        evaluate_calibration(spec)


def test_prediction_bound_covers_every_shared_noise_corner():
    points = [[Fraction(0),Fraction(1)],[Fraction(3)]]
    x = Fraction(3,5)
    d = Fraction(1,10)
    noise = Fraction(1,50)
    construction = lambda p: 2*p + 3
    for corner in product((-1,1), repeat=5):
        y0 = [(p,construction(p)+d*corner[0]+noise*corner[2+i]) for i,p in enumerate(points[0])]
        y1 = [(points[1][0],construction(points[1][0])+d*corner[1]+noise*corner[4])]
        fit = _fit(y0+y1)
        center, radius = _predict(x,fit,[y0,y1],d,noise)
        assert abs(construction(x)-center) <= radius
