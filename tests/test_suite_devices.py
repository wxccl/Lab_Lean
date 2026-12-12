"""Independent hand-calculated tables for the optional device adapters."""
from math import inf

import numpy as np

from lab.suite.devices import decode_devices, device_dataset_paths, plan_awg


def _dds_table(channels, values):
    names = [(f"{key}{c}", "<u4" if key == "freq" else "<u2")
             for key in ("freq", "phase", "amp") for c in channels]
    return np.array(values, dtype=names)


def _dds_mode(mode="synchronous", edge="rising"):
    return {"dds": {"dds0": {"layout": "novatech-ea31611", "clock": "line0",
                              "clock_edge": edge, "update_mode": mode,
                              "phase_mode": "aligned", "first_line_repeat": False,
                              "channels": [0]}}}


def test_dds_decodes_registers_at_matching_independent_edges():
    previous = (10, 1, 16384, 0, 1023, 0)
    following = (11, 1, 4096, 0, 512, 0)
    tables = {"/devices/dds0/TABLE_DATA": _dds_table((0, 1), [previous, following])}
    events, gaps = decode_devices(tables, _dds_mode(), {"line0": [10, 20]})
    assert [event["tick"] for event in events] == [10, 20]
    a, b = (event["value"] for event in events)
    assert a["frequency_hz"] == "1" and a["phase_word"] == 16384 and a["phase_turns_mod_1"] == "0"
    assert b["phase_turns_mod_1"] == "1/4" and b["normalized_amplitude"] == "512/1023"
    assert all(event["kind"] == "dds_register" for event in events)
    assert gaps[0]["reason"] == "DDS_OUTPUT_UNVERIFIED"


def test_dds_requires_real_duplicate_and_explicit_falling_edge_for_async():
    old = (10, 1, 0, 0, 1023, 0)
    new = (100, 1, 0, 0, 1023, 0)
    path = "/devices/dds0/TABLE_DATA"
    prof = _dds_mode("asynchronous", "falling")
    events, gaps = decode_devices({path: _dds_table((0, 1), [old, old, new])},
                                  prof, {"line0": [1, 2]})
    assert events[0]["location"] == path + "[1]"
    assert events[1]["value"]["frequency_word"] == 100
    events, gaps = decode_devices({path: _dds_table((0, 1), [old, new, new])},
                                  prof, {"line0": [1, 2]})
    assert not events and "duplicate" in gaps[0]["message"]
    events, gaps = decode_devices({}, _dds_mode("asynchronous", "rising"), {"line0": [1]})
    assert not events and "falling" in gaps[0]["message"]


def test_camera_trigger_labels_have_precise_location_and_unknown_exposure():
    profile = {"camera": {"cam": {"layout": "triggerable-camera-ea31611",
                                   "tick_seconds": "1/1000000", "recovery_ticks": 5}}}
    path = "/devices/cam/EXPOSURES"
    table = np.array([(1e-5, b"img", b"atoms", 2e-6), (1.6e-5, b"img", b"dark", 2e-6)],
                     dtype=[("t", "<f8"), ("name", "S10"), ("frametype", "S10"),
                            ("trigger_duration", "<f8")])
    assert device_dataset_paths(profile) == [path]
    events, gaps = decode_devices({path: table}, profile, {})
    assert events[0] == {"channel": "cam", "tick": 10, "kind": "camera_trigger_request",
                         "value": {"trigger_duration_ticks": 2, "name": "img", "frametype": "atoms"},
                         "location": path + "[0]"}
    assert {g["reason"] for g in gaps} == {"CAMERA_TRIGGER_CONFLICT", "CAMERA_EXPOSURE_UNVERIFIED"}


def test_dds_checks_minimum_spacing_and_does_not_guess_modes():
    cfg = _dds_mode()
    cfg["dds"]["dds0"]["minimum_update_ticks"] = 4
    events, gaps = decode_devices({}, cfg, {"line0": [7, 9]})
    assert not events and "[7, 9]" in gaps[0]["message"]
    events, gaps = decode_devices({}, cfg, {"line0": [7, 7]})
    assert not events and "duplicate" in gaps[0]["message"]
    cfg["dds"]["dds0"].pop("phase_mode")
    events, gaps = decode_devices({}, cfg, {"line0": [7, 11]})
    assert not events and "phase_mode" in gaps[0]["message"]


def test_awg_dual_cursor_skips_waits_and_software_stage_only():
    plan = plan_awg([
        {"channels": [{"wait_ticks": 1, "width_ticks": 4}, None]},
        {"channels": [None, {"wait_ticks": 2, "width_ticks": 4}]},
        {"channels": [{"wait_ticks": 3, "width_ticks": 0}, None]},
        {"channels": [None, None]}], 20)
    assert plan["channel_durations"] == [8, 6] and plan["stop_tick"] == 28
    assert [s["start_tick"] for s in plan["segments"]] == [21, 22]
    path = "/devices/runner/FUNCTION_TABLE"
    table = np.array([(-inf, b"prepare", b"opaque", b"", b""), (inf, b"cleanup", b"opaque", b"", b"")],
                     dtype=[("t", "<f8"), ("name", "S20"), ("source", "S50"),
                            ("args", "S10"), ("kwargs", "S10")])
    profile = {"awg": {"runner": {"layout": "functionrunner-ea31611"}}}
    assert device_dataset_paths(profile) == [path]
    events, gaps = decode_devices({path: table}, profile, {})
    assert not events and gaps[0]["reason"] == "AWG_CALLBACK_ONLY"
    assert "opaque" not in str(gaps)
