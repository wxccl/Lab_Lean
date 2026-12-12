"""Exercise the typed W22 request projection inside a W24 booking."""
import json
from pathlib import Path

from lab.workflow.verify import _profile_revision, evaluate_workflow


FIXTURES = Path(__file__).parent / "fixtures" / "workflow"


def test_suite_shot_has_to_fit_the_bound_batch_booking(tmp_path):
    profile = {"schema_version":1,"tick_ns":10,
        "clocks":[{"id":"clock","dataset":"/devices/prawn/PULSE_PROGRAM_0","half_cycle_ticks":1,
                   "minimum_half_period":5,"max_instructions":200,"start_tick":0}],
        "ni":[{"device":"ni","clock_id":"clock","digital":{"gate":"port0/line1"},"analog":{}}]}
    profile_path = tmp_path/"profile.json"
    profile_path.write_text(json.dumps(profile),encoding="utf-8")
    plan = json.loads((FIXTURES/"healthy.json").read_text(encoding="utf-8"))
    plan["profile_revision"] = _profile_revision(profile)
    plan["workflow"]["calibration"]["profile_revision"] = plan["profile_revision"]
    plan["shot_inputs"] = {"readout":{"source":"gate.py"}}
    plan["schedule"]["resources"]["gateport"] = {"kind":"port","channel":"gate","recovery_ticks":0}
    task = plan["schedule"]["transition_tasks"]["capture"][0]
    task["uses"].append({"resource":"gateport"})
    task["shot"] = "readout"
    path = tmp_path/"batch.json"
    path.write_text(json.dumps(plan),encoding="utf-8")
    shot = tmp_path/"gate.py"
    shot.write_text("gate.go_low(0*tick)\ngate.go_high(1*tick)\ngate.go_low(2*tick)\n",encoding="utf-8")
    assert evaluate_workflow(path,profile_path)["overall"] == "PASS"
    shot.write_text("gate.go_low(0*tick)\ngate.go_high(1*tick)\ngate.go_low(4*tick)\n",encoding="utf-8")
    report = evaluate_workflow(path,profile_path)
    assert report["overall"] == "FAIL"
    assert report["first_violation"]["reason"] == "SHOT_OUTSIDE_TASK"
    assert report["first_violation"]["details"]["event"]["line"] == 3
    profile["tick_ns"] = 20
    profile_path.write_text(json.dumps(profile),encoding="utf-8")
    stale = evaluate_workflow(path,profile_path)
    assert stale["overall"] == "UNKNOWN"
    assert stale["findings"][1]["actual"]["reason"] == "PROFILE_REVISION_MISMATCH"
