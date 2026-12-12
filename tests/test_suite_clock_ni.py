"""Tests use small structured arrays matching the named HDF5 fields."""
import numpy as np
import pytest

from lab.suite.clocks import decode_clock
from lab.suite.ni import decode_ni


CLOCK = {
    "id": "prawn.clock0", "dataset": "/devices/prawn/PULSE_PROGRAM_0",
    "half_cycle_ticks": 2, "start_tick": 7,
    "minimum_half_period": 5, "max_instructions": 3,
}
NI = {
    "device": "ni", "clock_id": "prawn.clock0",
    "digital": {"gate": "port0/line1"}, "analog": {"laser": "ao0"},
}


def program(*rows, kind="<i8"):
    return np.array(list(rows), dtype=[("half_period", kind), ("reps", kind)])


def outputs(values=(0, 2, 0, 0)):
    return {
        "DO": np.array([(value,) for value in values], dtype=[("port0", "u1")]),
        "AO": np.array([(v,) for v in [1, 0.1, 3, 3]], dtype=[("ao0", "<f4")]),
    }


@pytest.mark.parametrize("kind", ["<i8", "<i4", "<u4"])
def test_clock_accumulates_rising_ticks_and_skips_stop(kind):
    assert decode_clock(program((5, 2), (6, 2), (0, 0), kind=kind), CLOCK) == {
        "prawn.clock0": [7, 27, 47, 71]
    }


def test_at_capacity_uses_reserved_stop():
    assert decode_clock(program((5, 4)), {**CLOCK, "max_instructions": 1}) == {
        "prawn.clock0": [7, 27, 47, 67]
    }


@pytest.mark.parametrize(("rows", "issue"), [
    ([(5, 1), (6, 0), (0, 0)], r"PULSE_PROGRAM_0\[1\].*WAIT"),
    ([(0, 0), (5, 1)], r"PULSE_PROGRAM_0\[0\].*stop before"),
    ([(5, 1)], "terminal stop is missing"),
    ([(4, 1), (0, 0)], "outside supported range"),
    ([(5, 250_001), (0, 0)], "expansion exceeds"),
    ([(5, 2**32), (0, 0)], "outside supported range"),
])
def test_clock_does_not_invent_trace(rows, issue):
    with pytest.raises(ValueError, match=issue):
        decode_clock(program(*rows), CLOCK)


def test_ni_readback_packed_bit_and_exact_float32():
    clocks = decode_clock(program((5, 2), (6, 2), (0, 0)), CLOCK)
    events = decode_ni(outputs(), NI, clocks)
    assert [(e["tick"], e["value"]) for e in events if e["channel"] == "gate"] == [
        (7, False), (27, True), (47, False),
    ]
    analog = [e for e in events if e["channel"] == "laser"]
    assert [e["tick"] for e in analog] == [7, 27, 47]
    assert analog[1] == {
        "channel": "laser", "kind": "analog", "tick": 27,
        "value": "0.100000001490116119384765625", "location": "/devices/ni/AO[1].ao0",
    }
    assert events[0]["location"] == "/devices/ni/DO[0].port0"


@pytest.mark.parametrize(("values", "issue"), [
    ((0, 0, 0, 0), "all-zero fallback"),
    ((0, 2, 0, 2), r"DO\[3\].*terminal duplicate"),
    ((0, 1, 0, 0), r"DO\[1\].*no channel binding"),
])
def test_ni_refuses_to_assume_same_worker_behavior(values, issue):
    with pytest.raises(ValueError, match=issue):
        decode_ni(outputs(values), NI, {"prawn.clock0": [7, 27, 47, 71]})


def test_ni_requires_named_clock_and_completion_tick():
    with pytest.raises(ValueError, match="clock .* missing"):
        decode_ni(outputs(), NI, {"prawn.clock1": [7, 27, 47, 71]})
    with pytest.raises(ValueError, match="one record per rising tick"):
        decode_ni(outputs(), NI, {"prawn.clock0": [7, 27, 47]})
