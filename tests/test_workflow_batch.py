import copy

import pytest

from lab.workflow.batch import explore_batch


def edge(key, source, target, outcome="ok", low=1, high=None, guard=None):
    row = {"id": key, "from": source, "to": target, "outcome": outcome,
           "min_ticks": low, "max_ticks": low if high is None else high}
    if guard is not None:
        row["guard"] = {"attempts_remaining": guard}
    return row


def workflow():
    states = {name: {"phase": name, "timeout_ticks": 9}
              for name in ("warmup", "stabilize", "calibrate", "validate", "acquire", "drift")}
    states.update(done={"phase": "done"}, abort={"phase": "abort"})
    return {
        "initial": "warmup", "max_attempts": 2, "budget_ticks": 30,
        "calibration": {"id": "pi", "profile_revision": "rev1", "valid_for_ticks": 3},
        "states": states,
        "transitions": [
            edge("heat", "warmup", "stabilize"),
            edge("stabilize", "stabilize", "calibrate"),
            edge("attempt", "calibrate", "validate"),
            edge("retry", "calibrate", "calibrate", "fail", guard=True),
            edge("exhausted", "calibrate", "abort", "fail", guard=False),
            edge("validate", "validate", "acquire"),
            edge("record", "acquire", "drift", low=3),
            edge("drift-ok", "drift", "done"),
            edge("drift-abort", "drift", "abort", "drift"),
        ],
    }


def check(data, **kwargs):
    return explore_batch(data, profile_revision=kwargs.pop("profile_revision", "rev1"),
                         max_states=kwargs.pop("max_states", 250), **kwargs)


def test_whole_interval_exact_boundary_and_observer_paths():
    traces = []
    answer = check(workflow(), on_transition=traces.append)
    assert answer["status"] == "PASS"
    assert answer["worst_duration_ticks"] == 9
    assert answer["worst_success_ticks"] == answer["worst_abort_ticks"] == 9
    assert answer["terminal_paths"] == {"abort": 3, "done": 2}
    assert any(path[-1]["transition"] == "exhausted" and len(path) == 4 for path in traces)


def test_last_tick_outside_validity_even_though_start_is_valid():
    data = workflow()
    next(x for x in data["transitions"] if x["id"] == "record")["max_ticks"] = 4
    answer = check(data)
    assert answer["reason"] == "CALIBRATION_EXPIRES"
    witness = answer["witness"]
    assert (witness["transition"], witness["start_tick"], witness["end_tick"]) == ("record", 4, 8)
    assert witness["calibration"]["valid_until_tick"] == 7
    assert len(witness["path"]) == 5


def test_drift_revokes_cal_and_stability():
    data = workflow()
    row = next(x for x in data["transitions"] if x["id"] == "drift-abort")
    row["to"] = "acquire"
    answer = check(data)
    assert answer["reason"] == "CALIBRATION_MISSING"
    assert [x["transition"] for x in answer["witness"]["path"]][-2:] == ["drift-abort", "record"]


def test_retry_exhaustion_false_successor():
    data = workflow()
    next(x for x in data["transitions"] if x["id"] == "exhausted")["to"] = "acquire"
    answer = check(data)
    assert answer["reason"] == "CALIBRATION_MISSING"
    assert answer["witness"]["retry_exhausted"]
    assert answer["witness"]["attempts"] == 2
    assert [x["transition"] for x in answer["witness"]["path"]] == [
        "heat", "stabilize", "retry", "exhausted", "record"]


def test_graph_author_cannot_manufacture_passed_calibration():
    data = workflow()
    next(x for x in data["transitions"] if x["id"] == "stabilize")["to"] = "validate"
    assert check(data)["reason"] == "CALIBRATION_NOT_VALIDATABLE"
    assert check(workflow(), profile_revision="rev2")["reason"] == "CALIBRATION_REVISION"


def test_explicit_timeout_and_unhandled_timeout():
    data = workflow()
    data["transitions"].append(edge("heat-timeout", "warmup", "abort", "timeout", low=9))
    assert check(data)["status"] == "PASS"
    bad = copy.deepcopy(data)
    bad["transitions"][-1]["to"] = "acquire"
    assert check(bad)["reason"] == "UNHANDLED_TIMEOUT"
    bad["transitions"][-1]["min_ticks"] = 8
    with pytest.raises(ValueError, match="timeout"):
        check(bad)


def test_shortest_path_competing_violations():
    data = workflow()
    data["transitions"].append(edge("shorter", "warmup", "acquire", "fail"))
    data["calibration"]["valid_for_ticks"] = 1
    answer = check(data)
    assert answer["reason"] == "CALIBRATION_MISSING"
    assert [x["transition"] for x in answer["witness"]["path"]] == ["shorter", "record"]


def test_zero_cycle_and_exploration_cap():
    data = workflow()
    data["transitions"].append(edge("forever", "warmup", "warmup", "fail", low=0))
    assert check(data)["reason"] == "ZERO_TIME_CYCLE"
    result = check(workflow(), max_states=2)
    assert result["status"] == "UNKNOWN"
    assert result["reason"] == "STATE_LIMIT"
    assert not result["exploration_complete"] and result["worst_duration_ticks"] is None


def test_total_budget_and_deadlock():
    data = workflow()
    data["budget_ticks"] = 7
    assert check(data)["reason"] == "BUDGET_EXCEEDED"
    data = workflow()
    data["transitions"].remove(next(x for x in data["transitions"] if x["id"] == "validate"))
    result = check(data)
    assert result["reason"] == "DEADLOCK"
    assert result["witness"]["state"] == "validate"
    assert result["witness"]["arrival_transition"] == "attempt"


def test_path_limit_avoids_claiming_termination():
    data = workflow()
    data["transitions"] = [edge("poll", "warmup", "warmup", "fail")]
    data["budget_ticks"] = 1000
    result = check(data, max_states=1000)
    assert result["status"] == "UNKNOWN" and result["reason"] == "PATH_LIMIT"
    assert result["max_depth_checked"] == result["path_step_limit"] == 512
    assert result["worst_duration_ticks"] is None


def test_safe_exit_is_not_a_successful_batch():
    data = workflow()
    data["transitions"] = [edge("heat-timeout", "warmup", "abort", "timeout", low=9)]
    result = check(data, max_states=2)
    assert result["status"] == "PASS"
    assert result["worst_abort_ticks"] == 9 and result["worst_success_ticks"] is None
