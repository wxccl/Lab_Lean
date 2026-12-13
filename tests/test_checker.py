"""Focused validation of report rendering and project/source trust."""
import os

from lab.check import evaluate
from lab.check.lean import PINNED_VERSION, _lean_binary
from lab.check.report import report_html, terminal
from lab.contract import make_lock, validate_project
from lab.formalize import generate

GOAL = """Model: resonant square pulse with fixed axis
Target angle / pi = 0.300 +/- 0.005
Pi time: [99, 101] tick
"""


def _project(tmp_path):
    study = tmp_path / "study"
    nested = study / "sequence"
    nested.mkdir(parents=True)
    (study / "paper.txt").write_text(GOAL, encoding="utf-8")
    (nested / "pulse.py").write_text(
        "gate.go_high(10 * tick)\ngate.go_low(41 * tick)\n", encoding="utf-8")
    out = tmp_path / "out.lab"
    out.mkdir()
    return out, validate_project(out, generate(study, out))


def test_nested_frozen_source_and_read_only_partial(tmp_path):
    out, project = _project(tmp_path)
    assert any(s["path"] == "source/sequence/pulse.py" for s in project["sources"])
    result = evaluate(out, project, make_lock(project), only="CTRL-002")
    findings = {row["id"]: row for row in result["findings"]}
    assert result["exit_code"] == 1 and result["checked_scope"] == "PARTIAL"
    assert findings["CTRL-002"]["witness"]["p"] == 100
    assert "LEAN-001" not in findings
    assert "source/sequence/pulse.py:2" in terminal(result, "CTRL-002")
    assert "31/100" in report_html(result)


def test_model_origin_is_rechecked_and_legacy_locks_remain_valid(tmp_path):
    out, project = _project(tmp_path)
    goal = project["goal"]
    assert goal["location"]["line"] == 2
    assert goal["model_location"]["line"] == 1
    goal["model_location"] = goal["location"]
    assert evaluate(out, project, make_lock(project), only="CTRL-002")["overall"] == "INVALID"

    del goal["model_location"]
    lock = make_lock(project)
    result = evaluate(out, validate_project(out, project), lock, only="CTRL-002")
    assert result["overall"] == "FAIL"
    angle = next(row for row in result["findings"] if row["id"] == "CTRL-002")
    assert {"source_id": goal["location"]["source_id"], "line": 1} in angle["locations"]
    assert make_lock(project) == lock


def test_stale_during_extraction(tmp_path, monkeypatch):
    out, project = _project(tmp_path)
    sequence = out / "source/sequence/pulse.py"

    def extraction_with_changed_snapshot(directory, sources, *, warning_locations=None):
        sequence.write_text("changed", encoding="utf-8")
        raise ValueError("source role or SHA-256 changed")

    monkeypatch.setattr("lab.formalize.extract", extraction_with_changed_snapshot)
    result = evaluate(out, project, make_lock(project))
    assert result["technical"] == "OK" and result["exit_code"] == 2
    assert "STALE" in result["findings"][0]["message"]


def test_check_reports_first_unsupported_statement_without_changing_project(tmp_path):
    script = tmp_path / "unsupported.py"
    script.write_text("gate.go_high(4 * tick)\nlevel = 2\nvalue = levels[level]\n",
                      encoding="utf-8")
    out = tmp_path / "out.lab"
    out.mkdir()
    project = generate(script, out)
    # Diagnostics are regenerated from the snapshot. The v1 project and lock
    # keep the same contents and schema as the previous release.
    assert "location" not in project["gaps"][-1]
    result = evaluate(out, project, make_lock(project))
    assert result["overall"] == "UNKNOWN"
    assert result["root_causes"][0] == "TIME-001"
    time = next(row for row in result["findings"] if row["id"] == "TIME-001")
    assert time["locations"] == [{"source_id": "S001", "line": 3}]
    assert "source/unsupported.py:3" in terminal(result, "TIME-001")


def test_unlocated_missing_edge_has_no_invented_source_line(tmp_path):
    script = tmp_path / "one_edge.py"
    script.write_text("gate.go_high(4 * tick)\n", encoding="utf-8")
    out = tmp_path / "out.lab"
    out.mkdir()
    project = generate(script, out)
    result = evaluate(out, project, make_lock(project))
    time = next(row for row in result["findings"] if row["id"] == "TIME-001")
    assert time["status"] == "UNKNOWN" and time["locations"] == []


def test_no_implicit_elan_install(tmp_path, monkeypatch):
    elan_home = tmp_path / ".elan"
    home_bin = elan_home / "bin"
    home_bin.mkdir(parents=True)
    shim = home_bin / ("lean.exe" if os.name == "nt" else "lean")
    shim.write_text("placeholder", encoding="utf-8")
    monkeypatch.setenv("ELAN_HOME", str(elan_home))
    assert _lean_binary(str(shim)) is None
    installed = elan_home / "toolchains" / f"leanprover--lean4---v{PINNED_VERSION}" / "bin" / shim.name
    installed.parent.mkdir(parents=True)
    installed.write_text("placeholder", encoding="utf-8")
    assert _lean_binary(str(shim)) == installed.resolve()
