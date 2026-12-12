import pytest

from lab.workflow.resources import check_schedule


def task(id, start, end, resource, *, after=None, **demand):
    return {"id": id, "start": start, "end": end, "after": after or [],
            "uses": [{"resource": resource, **demand}]}


def schedule(*tasks, capacity=1, recovery=0, kind="device", budget=None):
    spec = {"resources": {"detector": {"kind":kind, "recovery_ticks": recovery}},
            "tasks": list(tasks)}
    if capacity is not None:
        spec["resources"]["detector"]["capacity"] = capacity
    if budget is not None:
        spec["budget_ticks"] = budget
    return spec


def test_touching_half_open_windows_pass():
    spec = schedule(task("a", 0, 8, "detector"), task("b", 8, 10, "detector", after=["a"]))
    result = check_schedule(spec)
    assert result["status"] == "PASS"
    assert result["details"]["finish_tick"] == 10


def test_conflict_witness_is_capacity_specific():
    spec = schedule(task("z", 1, 4, "detector"), task("a", 2, 5, "detector"))
    result = check_schedule(spec)
    assert (result["status"], result["reason"]) == ("FAIL", "CAPACITY_EXCEEDED")
    assert result["details"]["resource"] == "detector"
    assert result["details"]["tasks"] == ["a", "z"]
    assert result["details"]["interval"] == [2, 4]
    spec["resources"]["detector"]["capacity"] = 2
    assert check_schedule(spec)["status"] == "PASS"


def test_cooldown_extends_occupancy():
    spec = schedule(task("a", 0, 5, "detector"), task("b", 6, 10, "detector"), recovery=3)
    result = check_schedule(spec)
    assert result["details"]["interval"] == [6, 8]
    assert result["details"]["bookings"][0]["release"] == 8
    assert result["details"]["bookings"][0]["end"] == 5


def test_missing_recovery_reports_unknown_preserving_certain_failure():
    result = check_schedule(schedule(task("a", 0, 4, "detector"), recovery=None))
    assert (result["status"], result["reason"]) == ("UNKNOWN", "RECOVERY_UNKNOWN")
    assert result["location"].endswith("recovery_ticks")
    result = check_schedule(schedule(task("a", 0, 4, "detector"), task("b", 2, 3, "detector"), recovery=None))
    assert (result["status"], result["reason"]) == ("FAIL", "CAPACITY_EXCEEDED")


def test_power_exact():
    spec = schedule(task("a", 0, 10, "detector", amount="0.1"),
                    task("b", 0, 10, "detector", amount="0.2"), capacity="0.3", kind="power")
    assert check_schedule(spec)["status"] == "PASS"
    spec["resources"]["detector"]["capacity"] = "0.299999999999999999"
    assert check_schedule(spec)["details"]["requested"] == "3/10"


def test_clock_compatibility():
    a = task("a", 0, 10, "detector", mode="80MHz")
    b = task("b", 5, 12, "detector", mode="80MHz")
    spec = schedule(a, b, kind="clock", capacity=None)
    assert check_schedule(spec)["status"] == "PASS"
    b["uses"][0]["mode"] = "160MHz"
    result = check_schedule(spec)
    assert result["reason"] == "CLOCK_MODE_CONFLICT"
    assert result["details"]["modes"] == ["160MHz", "80MHz"]
    del b["uses"][0]["mode"]
    assert check_schedule(spec)["reason"] == "CLOCK_MODE_UNKNOWN"


def test_port_aliases_bind_to_same_profile_identity():
    spec = {
        "resources": {"gate": {"kind": "port", "channel": "gate", "recovery_ticks": 0},
                      "alias": {"kind": "port", "channel": "gate", "recovery_ticks": 0}},
        "tasks": [task("a", 0, 3, "gate"), task("b", 1, 2, "alias")],
    }
    assert check_schedule(spec)["reason"] == "RESOURCE_UNBOUND"
    profile = {"ni": [{"device": "ni", "digital": {"gate": "port0/line1"}}]}
    result = check_schedule(spec, profile)
    assert result["reason"] == "CAPACITY_EXCEEDED"
    assert result["details"]["tasks"] == ["a", "b"]


def test_wall_budget_and_precedence():
    a = task("a", 1, 4, "detector")
    b = task("b", 2, 6, "detector", after=["a"])
    spec = schedule(a, b, capacity=2, recovery=2, budget=7)
    assert check_schedule(spec)["reason"] == "PRECEDENCE_VIOLATION"
    b["start"] = 4
    assert check_schedule(spec)["reason"] == "BUDGET_EXCEEDED"
    assert check_schedule(spec)["details"]["interval"] == [7, 8]
    spec["budget_ticks"] = 8
    assert check_schedule(spec)["status"] == "PASS"


@pytest.mark.parametrize("invalid", [True, 1.1, -1, "1/0"])
def test_invalid_capacity_rejected(invalid):
    with pytest.raises(ValueError):
        check_schedule(schedule(task("a", 0, 2, "detector"), capacity=invalid, kind="power"))
