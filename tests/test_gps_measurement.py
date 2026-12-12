from copy import deepcopy
from fractions import Fraction

import pytest

from lab.science.measurement import KERNEL, conditional_parity, evaluate_measurement


def sample():
    return {
        "kernel": KERNEL, "herald_mode": "H", "signal_mode": "S", "herald_count": 1,
        "joint_counts": [{"H": 1, "S": 0, "count": 10}, {"H": 1, "S": 1, "count": 30},
                         {"H": 0, "S": 1, "count": 60}],
        "classification_flips": 2, "classification_scope": "signal-only-fixed-herald",
    }


def test_exact_parity_and_classifier_bound():
    result = evaluate_measurement(sample())
    assert result["status"] == "PASS"
    actual = result["actual"]
    assert actual["herald_fraction"] == "2/5"
    assert actual["parity"] == "-1/2"
    assert actual["parity_interval"] == ["-3/5", "-2/5"]
    assert result["lean"]["arguments"] == [10, 30, -20, 40, 2]


@pytest.mark.parametrize(("change", "status", "reason"), [
    ({"herald_mode": "S", "signal_mode": "H"}, "FAIL", "ROLE_MISMATCH"),
    ({"kernel": "oscillator-displaced-parity"}, "UNKNOWN", "KERNEL_UNSUPPORTED"),
    ({"herald_count": 9}, "UNKNOWN", "EMPTY_HERALD"),
    ({"min_herald_count": 41}, "UNKNOWN", "HERALD_TOO_SMALL"),
    ({"classification_scope": "herald-label-may-flip"}, "UNKNOWN", "FLIP_SCOPE_UNSUPPORTED"),
])
def test_kernel_role_and_denominator_guards(change, status, reason):
    result = evaluate_measurement({**sample(), **change})
    assert (result["status"], result["reason"]) == (status, reason)
    if reason == "EMPTY_HERALD":
        assert result["actual"]["parity"] is None


def test_model_conditional_mass_and_parity():
    joint = [{"H": 0, "S": 0, "p": 0.125}, {"H": 0, "S": 1, "p": 0.375},
             {"H": 1, "S": 1, "p": 0.5}]
    assert conditional_parity(joint, 0) == (0.5, -0.5)
    assert conditional_parity(joint, 2) == (0.0, None)
    with pytest.raises(ValueError, match="归一化"):
        conditional_parity(joint[:-1], 0)


def statistical_case():
    return {**sample(), "statistics": {
        "iid": True, "frozen_before_data": True, "drift_handled": True, "fixed_event": True,
        "radius": "3/4", "family_size": 2, "alpha": "1/20", "min_samples": 2,
        "planned_trials": 4, "anticipated_herald_probability": "1/2",
    }}


def test_statistics_and_exact_prospective_yield():
    result = evaluate_measurement(statistical_case())
    assert result["status"] == "PASS"
    stats = result["actual"]["statistics"]
    assert stats["conditional_interval"] == ["-1", "7/20"]
    assert Fraction(stats["upper_family_failure_probability"]) <= Fraction(1,20)
    assert stats["prospective_probability_enough_heralds"] == "11/16"


@pytest.mark.parametrize("flag", ["iid","frozen_before_data","drift_handled","fixed_event"])
def test_inference_refuses_uncontrolled_selection_or_drift(flag):
    spec = statistical_case()
    spec["statistics"][flag] = False
    result = evaluate_measurement(spec)
    assert result["status"] == "UNKNOWN"
    assert result["actual"]["statistics"]["missing_assumptions"] == [flag]


def test_stricter_family_bound_remains_unknown():
    spec = statistical_case()
    spec["statistics"]["alpha"] = "1/100000"
    result = evaluate_measurement(spec)
    assert result["status"] == "UNKNOWN"
    assert result["actual"]["statistics"]["conditional_interval"] is None


def test_malformed_count_rejected():
    spec = deepcopy(sample())
    spec["joint_counts"].append(spec["joint_counts"][0].copy())
    with pytest.raises(ValueError, match="重复"):
        evaluate_measurement(spec)
