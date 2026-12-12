"""Independent black-box acceptance of batch plans via the public lab check CLI."""
from pathlib import Path
import runpy

import pytest

FIXTURES = Path(__file__).parent / "fixtures" / "workflow"
HARNESS = runpy.run_path(str(FIXTURES / "run_acceptance.py"))
EXPECTED = HARNESS["read_json"](FIXTURES / "expected.json")


@pytest.mark.parametrize("name", EXPECTED)
def test_batch_end_to_end(name, tmp_path):
    report = HARNESS["run_case"](name, tmp_path / name)
    oracle = EXPECTED[name]
    assert report["exit_code"] == oracle["code"]
    assert report["overall"] == oracle["overall"]
    assert report["checked_scope"] in {"FULL", "PARTIAL"}
    assert isinstance(report["findings"], list) and report["findings"]
    assert isinstance(report["root_causes"], list)
    by_id = {finding["id"]: finding for finding in report["findings"]}
    assert len(by_id) == len(report["findings"])
    assert set(report["root_causes"]) <= set(by_id)
    html = (tmp_path / name / "report" / "index.html").read_text(encoding="utf-8")
    assert "<html" in html and report["overall"] in html
    assert by_id["EMP-001"]["status"] == "NOT_RUN"
    if "finding" in oracle:
        diagnostic = by_id[oracle["finding"]]
        assert diagnostic["status"] == oracle["finding_status"]
        assert diagnostic["locations"], diagnostic
        assert f'id="{oracle["finding"]}"' in html
    first = report["first_violation"]
    if name == "healthy":
        assert first is None
        assert report["analysis"]["worst_duration_ticks"] == 24
    elif name == "retry-exhausted-acquires":
        assert diagnostic["actual"]["reason"] == "CALIBRATION_MISSING"
        assert first["id"] == "BATCH-001"
        assert first["retry_exhausted"] and first["attempts"] == 2
        assert (first["start_tick"], first["end_tick"]) == (13, 21)
        assert [step["transition"] for step in first["path"]] == [
            "warm-ok", "stable-ok", "cal-trial-failed", "cal-retry-failed", "capture",
        ]
    elif name == "calibration-expires":
        assert diagnostic["actual"]["reason"] == "CALIBRATION_EXPIRES"
        assert (first["calibration"]["valid_until_tick"], first["end_tick"]) == (19, 20)
    elif name == "parallel-conflict":
        assert first["reason"] == "CAPACITY_EXCEEDED"
        assert first["details"]["resource"] == "detector"
        assert first["details"]["interval"] == [14, 16]
        assert first["details"]["tasks"] == ["4.capture.imaging", "4.capture.monitor"]
    elif name == "missing-recovery":
        assert first is None
        assert diagnostic["actual"]["reason"] == "RECOVERY_UNKNOWN"
        assert diagnostic["actual"]["details"]["resource"] == "detector"
    elif name == "state-limit":
        assert first is None
        assert diagnostic["actual"]["reason"] == "STATE_LIMIT"
        assert 0 < report["analysis"]["checked_states"] <= 2
        assert report["analysis"]["worst_duration_ticks"] is None


def test_calibration_expires_at_half_open_endpoint(tmp_path):
    plan = HARNESS["read_json"](FIXTURES / "healthy.json")
    plan["workflow"]["calibration"]["valid_for_ticks"] = 8
    report = HARNESS["run_case"]("endpoint", tmp_path / "endpoint", plan=plan)
    assert report["exit_code"] == 0, report


def test_later_duration_inside_admitted_interval_is_explored(tmp_path):
    plan = HARNESS["read_json"](FIXTURES / "healthy.json")
    plan["workflow"]["calibration"]["valid_for_ticks"] = 8
    capture = next(edge for edge in plan["workflow"]["transitions"] if edge["id"] == "capture")
    capture["max_ticks"] = 9
    report = HARNESS["run_case"]("late-endpoint", tmp_path / "late-endpoint", plan=plan)
    assert report["exit_code"] == 1, report
    diagnostic = next(row for row in report["findings"] if row["id"] == "BATCH-001")
    assert diagnostic["status"] == "FAIL" and diagnostic["witness"], diagnostic


def test_recovery_applies_across_transition_boundary(tmp_path):
    plan = HARNESS["read_json"](FIXTURES / "healthy.json")
    tasks = plan["schedule"]["transition_tasks"]
    tasks["warm-ok"] = [{"id": "first", "start": 0, "end": 5, "after": [],
                         "uses": [{"resource": "detector"}]}]
    tasks["stable-ok"] = [{"id": "second", "start": 0, "end": 1, "after": [],
                           "uses": [{"resource": "detector"}]}]
    report = HARNESS["run_case"]("cross-recovery", tmp_path / "cross-recovery", plan=plan)
    assert report["exit_code"] == 1, report
    diagnostic = next(row for row in report["findings"] if row["id"] == "RESOURCE-001")
    assert diagnostic["status"] == "FAIL" and diagnostic["witness"], diagnostic


def test_batch_budget_covers_last_resource_release(tmp_path):
    plan = HARNESS["read_json"](FIXTURES / "healthy.json")
    plan["schedule"]["resources"]["detector"]["recovery_ticks"] = 15
    report = HARNESS["run_case"]("release-after-completion", tmp_path / "covered", plan=plan)
    assert report["exit_code"] == 0, report
    assert report["analysis"]["worst_duration_ticks"] == 24
    assert report["analysis"]["worst_batch_and_release_ticks"] == 34

    plan["workflow"]["budget_ticks"] = 24
    report = HARNESS["run_case"]("release-over-budget", tmp_path / "excess", plan=plan)
    assert report["exit_code"] == 1, report
    first = report["first_violation"]
    assert first["id"] == "RESOURCE-001" and first["reason"] == "BUDGET_EXCEEDED"
    assert first["details"]["interval"] == [24, 31]
