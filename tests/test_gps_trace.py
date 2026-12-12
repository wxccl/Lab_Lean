import pytest

from lab.science.gps_trace import reconstruct_trace


def fixture():
    payload = {"schema_version": 1, "profile_revision": "test.r1", "tick_ns": 10**6,
               "epoch_tick": 0, "prepared_total": 2, "manifold": "F1", "events": []}
    common = {"phase_modulus": 256, "phase_sign": -1, "reference": "lo", "setup_ticks": 1}
    calibration = {"schema_version": 1, "profile_revision": "test.r1", "tick_ns": 10**6,
                   "valid_ticks": [0, 10],
                   "channels": {
                       "x": dict(common, operation="MW1", modes=["S", "A"], gain_hz_per_word=500),
                       "mix": dict(common, operation="SM", modes=["P","S","H"],
                                   gain_rad_per_second_per_word=250),
                       "blank": {"operation": "CLEAR", "modes": ["A"], "setup_ticks": 0},
                   },
                   "references": {"lo": {"origin_turns": 0, "drift_hz": 5, "mode": "pulse-latched"}}}
    return payload,calibration


def event(tick, channel, kind, value):
    return dict(tick=tick,channel=channel,kind=kind,value=value)


def words(channel):
    return [event(0,channel,"amplitude_word",1),event(0,channel,"phase_word",64)]


def test_signed_exact_phase_reset_and_window_endpoint():
    payload,cal = fixture()
    cal["valid_ticks"][1] = 5
    payload["events"] = words("x") + [event(1,"lo","reference_reset","1/4"),
        event(3,"x","gate",True),event(5,"x","gate",False)]
    result = reconstruct_trace(payload,cal)
    op, = result["operations"]
    assert result["status"]=="PASS"
    assert (op["start_tick"],op["end_tick"],op["angle_turns"],op["phase_turns"])==(3,5,"1","1/100")
    assert op["phase_terms"]["programmed_turns"]=="-1/4"
    assert op["source"]["reset"]=="/events/2"


def test_modulo_and_exchange_units_separate_from_clear():
    payload,cal = fixture()
    payload["events"] = words("mix") + [event(2,"mix","gate",True),event(4,"mix","gate",False),
        event(4,"blank","gate",True),event(5,"blank","gate",False)]
    result = reconstruct_trace(payload,cal)
    mix,clear = result["operations"]
    assert mix["exchange_action_rad"]=="1/2"
    assert mix["phase_turns"]=="19/25"
    assert "angle_turns" not in mix
    assert clear["id"]=="CLEAR" and "phase_turns" not in clear


@pytest.mark.parametrize(("change","reason"),[
    ("wait","WAIT_UNRESOLVED"),("overlap","OVERLAP_UNSUPPORTED"),
    ("expiry","CALIBRATION_WINDOW"),("reset","RESET_DURING_GATE"),
    ("setup","REGISTER_SETUP"),("continuous","CONTINUOUS_DRIVE_UNSUPPORTED"),
])
def test_timed_and_semantic_gaps(change, reason):
    payload,cal = fixture()
    middle = []
    if change=="expiry":
        cal["valid_ticks"][1] = 3
    if change=="setup":
        cal["channels"]["x"]["setup_ticks"] = 3
    if change=="continuous":
        cal["references"]["lo"]["mode"] = "continuous"
    if change in {"wait","overlap","reset"}:
        middle.append({"wait":event(3,"clock","wait",None),
                       "overlap":event(3,"blank","gate",True),
                       "reset":event(3,"lo","reference_reset","1/4")}[change])
    payload["events"] = words("x") + [event(2,"x","gate",True),*middle,event(4,"x","gate",False)]
    result = reconstruct_trace(payload,cal)
    assert result["status"]=="UNKNOWN" and result["reason"]==reason
    assert result["witness"]["location"].startswith("/events/")
