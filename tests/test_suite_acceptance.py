"""Black-box read-only acceptance cases for the first Suite payload profile."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import h5py
import numpy as np
import pytest


REPO = Path(__file__).resolve().parents[1]
VERSIONS = {"labscript": "3.4.2", "labscript_devices": "3.3.0"}
SCRIPT = ("gate.go_low(0*tick)\nspare.go_low(0*tick)\n"
          "gate.go_high(100*tick)\ngate.go_low(200*tick)\n")


def _connections(file, line=b"port0/line1"):
    fields = [(name, "S64") for name in ("name", "class", "parent", "parent port")]
    ct = file.create_dataset("connection table", data=np.array([
        (b"prawn", b"PrawnBlaster", b"None", b"None"),
        (b"prawn_pseudoclock_0", b"_PrawnBlasterPseudoclock", b"prawn", b"pseudoclock 0"),
        (b"prawn_clock_line_0", b"ClockLine", b"prawn_pseudoclock_0", b"GPIO 9"),
        (b"ni", b"NI_PXIe_6363", b"prawn_clock_line_0", b"internal"),
        (b"gate", b"DigitalOut", b"ni", line),
        (b"spare", b"DigitalOut", b"ni", b"port0/line2"),
    ], dtype=fields))
    ct.attrs["master_pseudoclock"] = "prawn"


def _hashes(paths):
    return [sha256(path.read_bytes()).hexdigest() for path in paths]


def _fixture(tmp, *, source=SCRIPT, globals_only=False, line=b"port0/line1",
             embed_script=True, version="3.3.0", payload=True):
    from lab.suite.hdf import inspect_h5

    request, expected, shot, anchor, conf = (
        tmp / n for n in ("sequence.py", "globals.json", "shot.h5", "known-ct.h5", "profile.json")
    )
    request.write_bytes(source.encode("utf8"))
    expected.write_text('{"scan":17}', encoding="utf8")
    with h5py.File(anchor, "w") as h5:
        _connections(h5)
    with h5py.File(shot, "w") as h5:
        h5.create_group("globals").attrs["scan"] = 17
        if not globals_only:
            h5.attrs["run number"] = 0
            h5.attrs["labscript_version"] = VERSIONS["labscript"]
            h5.attrs["labscript_devices_version"] = version
            if embed_script:
                h5.create_dataset("script", data=source)
            _connections(h5, line)
            if payload:
                # Independently authored four rising ticks [0, 100, 200, 300].
                # The buffered NI worker consumes [0, 2, 0] and reserves the
                # final duplicated word as its completion clock.
                h5.create_dataset("devices/prawn/PULSE_PROGRAM_0",
                                  data=np.array([(50, 4), (0, 0)],
                                                dtype=[("half_period", "<i4"), ("reps", "<i4")]))
                attrs = h5["devices/prawn"].attrs
                attrs["clock_frequency"] = 1e8
                attrs["is_master_pseudoclock"] = True
                attrs["external_clock_pin"] = "Content-Type: application/json null"
                attrs["max_instructions"] = 30000
                h5.create_dataset("devices/ni/DO",
                                  data=np.array([(0,), (2,), (0,), (0,)],
                                                dtype=[("port0", "<u4")]))
    profile = {
        "schema_version": 1, "tick_ns": 10,
        "connection_sha256": inspect_h5(anchor)["connection_sha256"],
        "plugin_versions": VERSIONS,
        "clocks": [{
            "id": "prawn.clock0", "dataset": "/devices/prawn/PULSE_PROGRAM_0",
            "half_cycle_ticks": 1, "start_tick": 0, "minimum_half_period": 5,
            "max_instructions": 30000,
        }],
        "ni": [{"device": "ni", "clock_id": "prawn.clock0",
                "digital": {"gate": "port0/line1", "spare": "port0/line2"}, "analog": {}}],
        "dds": {}, "camera": {}, "awg": {},
    }
    conf.write_text(json.dumps(profile), encoding="utf8")
    return request, shot, conf, expected


@pytest.mark.parametrize(("value", "unit", "tolerance", "expected", "delta_ns"), [
    ("980", "ns", "0", "FAIL", "20"),
    ("0.98", "us", "0", "FAIL", "20"),
    ("0.001", "ms", "0", "PASS", None),
    ("1/1000000", "s", "0", "PASS", None),
    ("199/2", "tick", "0", "FAIL", "5"),
    ("980", "ns", "20", "PASS", None),
])
def test_independent_target_on_paired_payload(tmp_path, value, unit, tolerance, expected, delta_ns):
    from lab.suite.verify import evaluate_suite

    script, shot, profile, expanded = _fixture(tmp_path)
    protected = (script, shot, profile, expanded, tmp_path / "known-ct.h5")
    original = _hashes(protected)
    target = {"quantity": "high_width", "channel": "gate", "value": value,
              "tolerance": tolerance, "unit": unit}
    report = evaluate_suite(script, shot_path=shot, profile_path=profile, globals_path=expanded,
                            connection_path=protected[-1], independent_target=target)
    findings = {row["id"]: row for row in report["findings"]}
    assert findings["SUITE-COMPARE"]["status"] == "PASS"
    assert findings["SUITE-TARGET"]["status"] == report["overall"] == expected
    assert findings["SUITE-TARGET"]["actual"]["width_ns"] == 1000
    assert report["first_mismatch"] is None
    if delta_ns is not None:
        mismatch = report["first_target_mismatch"]
        assert mismatch["witness"]["delta_ns"] == delta_ns
        assert mismatch["locations"][-1]["span"] == "/devices/ni/DO[2].port0"
    assert _hashes(protected) == original


def test_independent_target_respects_legacy_conflict_and_pairing(tmp_path):
    from lab.suite.verify import evaluate_suite

    script, shot, profile, expanded = _fixture(tmp_path)
    kwargs = {"profile_path": profile, "globals_path": expanded,
              "independent_target": {"quantity": "high_width", "channel": "gate",
                                     "value": "1", "tolerance": "0", "unit": "us"}}
    assert evaluate_suite(script, **kwargs)["overall"] == "UNKNOWN"
    config = json.loads(profile.read_text(encoding="utf8"))
    config["pulse_target"] = {"channel": "gate", "width_ticks": 99}
    profile.write_text(json.dumps(config), encoding="utf8")
    with pytest.raises(ValueError, match="pulse_target"):
        evaluate_suite(script, shot_path=shot, **kwargs)
    config["pulse_target"]["width_ticks"] = 100
    profile.write_text(json.dumps(config), encoding="utf8")
    assert evaluate_suite(script, shot_path=shot, **kwargs)["overall"] == "PASS"


@pytest.mark.parametrize(("link", "projection", "expected", "field"), [
    (None, "gate.go_high(100*tick)\ngate.go_low(200*tick)\n", "UNKNOWN", None),
    (10, "gate.go_high(100*tick)\ngate.go_low(200*tick)\n", "PASS", None),
    (10, "gate.go_high(101*tick)\ngate.go_low(201*tick)\n", "FAIL", "start"),
    (20, "gate.go_high(100*tick)\ngate.go_low(200*tick)\n", "FAIL", "tick_ns"),
    (10, "tick = 1e-7\ngate.go_high(100*tick)\ngate.go_low(200*tick)\n", "FAIL", "tick_ns"),
])
def test_study_requires_same_approved_angle_and_compiled_window(tmp_path, capsys, link, projection, expected, field):
    from lab.cli import main

    script, shot, profile, expanded = _fixture(tmp_path)
    paper = tmp_path / "method.txt"
    paper.write_text("Model: resonant square pulse with fixed axis\n"
                     "Target angle / pi = 0.500 +/- 0.000\n"
                     "Pi time: [200, 200] tick\n", encoding="utf8")
    sequence = tmp_path / "pulse.py"
    sequence.write_text(projection, encoding="utf8")
    sources = dict(P=paper, M=sequence, R=script, H=shot, C=profile, G=expanded)
    experiment = {"id": "E", "runs": [
        {"id": "angle", "kind": "rabi-square-v1", "inputs": {"paper": "P", "sequence": "M"},
         "binding": {"model_line": 1, "goal_line": 2, "calibration_line": 3,
                     "channel": "gate", "clock": "prawn.clock0"},
         "target": {"quantity": "theta_over_pi", "nominal": "1/2", "tolerance": "0",
                    "quantifier": "forall"}, "require": ["LEAN-001"]},
        {"id": "gate", "kind": "suite-shot-v1",
         "inputs": {"script": "R", "shot": "H", "suite_profile": "C", "globals": "G"},
         "target": {"quantity": "high_width", "channel": "gate", "value": "1000",
                    "unit": "ns", "tolerance": "0"}, "require": ["SUITE-TARGET"]},
    ]}
    if link is not None:
        experiment["links"] = [{"angle": "angle", "shot": "gate", "tick_ns": link}]
    manifest = tmp_path / "study.json"
    manifest.write_text(json.dumps({"schema_version": 1, "profile": "study-v1", "coverage": "declared",
                                    "id": "demo", "sources": {sid: {"path": path.name,
                                    "sha256": sha256(path.read_bytes()).hexdigest()}
                                    for sid, path in sources.items()}, "experiments": [experiment]}),
                        encoding="utf8")
    project = tmp_path / "test.lab"
    assert main(["formalize", str(manifest), "--out", str(project)]) == 0
    capsys.readouterr()
    pin = sha256(manifest.read_bytes()).hexdigest()
    code = main(["check", str(project), "--expect-sha256", pin, "--json"])
    report = json.loads(capsys.readouterr().out)
    assert code == report["exit_code"] == {"PASS": 0, "FAIL": 1, "UNKNOWN": 2}[expected]
    assert report["overall"] == expected
    assert report["acceptance"]["eligible"] == (code == 0)
    assert [run["overall"] for run in report["runs"]] == ["PASS", "PASS"]
    row = next(row for row in report["findings"] if row["id"].endswith(".STUDY-LINK"))
    assert row["status"] == expected and row["id"] in report["required"]
    if field:
        assert report["first_mismatch"] == row
        assert row["witness"]["field"] == field
    if field == "start":
        assert row["locations"][1:] == [{"source_id": "M", "line": 1},
                                        {"source_id": "R", "line": 3}]


def _run(tmp, inputs, expect, *, output="report", connection=None):
    script, shot, profile, expanded = inputs
    protected = (*inputs, connection) if connection else inputs
    original = _hashes(protected)
    env = {**os.environ, "PYTHONPATH": os.pathsep.join(
        p for p in (str(REPO / "src"), os.environ.get("PYTHONPATH")) if p),
        "PYTHONUTF8": "1"}
    completed = subprocess.run([
        sys.executable, "-m", "lab", "check", str(script), "--shot", str(shot),
        "--suite-profile", str(profile), "--globals", str(expanded),
        *(["--connection", str(connection)] if connection else []),
        "--out", str(tmp / output), "--json",
    ], cwd=tmp, env=env, text=True, encoding="utf8",
        capture_output=True, timeout=30, check=False)
    assert completed.returncode == expect, (completed.stdout, completed.stderr)
    assert _hashes(protected) == original
    report = json.loads(completed.stdout)
    assert report["exit_code"] == expect
    return report


def test_paired_compiled_equality_is_deterministic_and_read_only(tmp_path):
    files = _fixture(tmp_path)
    a = _run(tmp_path, files, 0, output="first")
    b = _run(tmp_path, files, 0, output="second")
    assert a["overall"] == "PASS"
    assert a == b


def test_report_directory_cannot_overwrite_expanded_input(tmp_path):
    script, shot, profile, expanded = _fixture(tmp_path)
    evidence = expanded.rename(tmp_path / "report.json")
    # The selected input is protected even if it resembles a previous report.
    evidence.write_text('{"overall":1,"findings":2,"checked_scope":3,"exit_code":4}', encoding="utf8")
    report = _run(tmp_path, (script, shot, profile, evidence), 3, output=".")
    assert report["overall"] == "ERROR"
    assert not (tmp_path / "index.html").exists()


def test_swapped_bits_retain_the_unchanged_sample_location(tmp_path):
    files = _fixture(tmp_path)
    with h5py.File(files[1], "a") as shot:
        shot["devices/ni/DO"][1] = (4,)
    first = _run(tmp_path, files, 1)["first_mismatch"]
    assert first["reason"] == "MISSING" and first["first_tick"] == 100
    assert first["compiled"]["sample_only"] and first["compiled"]["value"] is False
    assert first["compiled"]["location"] == "/devices/ni/DO[1].port0"


def test_first_difference_is_the_one_tick_digital_edge(tmp_path):
    report = _run(tmp_path, _fixture(tmp_path, source=SCRIPT.replace("100*tick", "101*tick")), 1)
    assert report["overall"] == "FAIL"
    item = report["first_mismatch"]
    assert item["channel"] == "gate"
    assert item["first_tick"] == 100
    assert "101" in json.dumps(item) and "100" in json.dumps(item)


@pytest.mark.parametrize("role", ["globals", "connection"])
@pytest.mark.parametrize("duplicate", [False, True])
def test_shot_cannot_supply_its_own_independent_anchor(tmp_path, role, duplicate):
    source, shot, profile, expanded = _fixture(tmp_path)
    anchor = shot
    if duplicate:
        anchor = tmp_path / "duplicate.h5"
        anchor.write_bytes(shot.read_bytes())
    inputs = (source, shot, profile, anchor if role == "globals" else expanded)
    report = _run(tmp_path, inputs, 3, connection=anchor if role == "connection" else None)
    assert report["overall"] == "INVALID"
    assert "shot" in report["findings"][0]["message"]


def test_explicit_connection_evidence_must_be_verified_even_with_profile_digest(tmp_path):
    inputs = _fixture(tmp_path)
    anchor = tmp_path / "known-ct.h5"
    assert _run(tmp_path, inputs, 0, connection=anchor)["overall"] == "PASS"
    with h5py.File(anchor, "w"):
        pass
    report = _run(tmp_path, inputs, 2, connection=anchor)
    assert report["overall"] == "UNKNOWN"
    assert "SUITE-CONNECTION" in report["root_causes"]
    assert report["first_mismatch"] is None
    assert all(row["id"] != "SUITE-PAIR" for row in report["findings"])


@pytest.mark.parametrize("changes", [
    {"globals_only": True},
    {"embed_script": False},
    {"line": b"port0/line3"},
    {"version": "0.0.0-unpinned"},
    {"payload": False},
])
def test_unbound_shot_never_reaches_compiled_acceptance(tmp_path, changes):
    report = _run(tmp_path, _fixture(tmp_path, **changes), 2)
    assert report["overall"] == "UNKNOWN"


def test_different_same_name_script_does_not_reuse_pairing(tmp_path):
    files = _fixture(tmp_path)
    files[0].write_text(SCRIPT + "# different contents\n", encoding="utf8")
    report = _run(tmp_path, files, 2)
    assert report["overall"] == "UNKNOWN"


def test_untrusted_source_is_never_executed(tmp_path):
    source = "from pathlib import Path\nPath('sentinel').write_text('should-not-exist')\n" + SCRIPT
    report = _run(tmp_path, _fixture(tmp_path, source=source), 2)
    assert report["overall"] == "UNKNOWN"
    assert not (tmp_path / "sentinel").exists()


def test_external_hdf_payload_link_never_contributes_evidence(tmp_path):
    from lab.suite.hdf import inspect_h5

    files = _fixture(tmp_path)
    outside = tmp_path / "outside.h5"
    with h5py.File(outside, "w") as h5:
        h5.create_dataset("words", data=np.array([(0,), (2,), (0,), (0,)],
                                                dtype=[("port0", "<u4")]))
    with h5py.File(files[1], "r+") as h5:
        del h5["devices/ni/DO"]
        h5["devices/ni/DO"] = h5py.ExternalLink(str(outside), "/words")
    before = _hashes((*files, outside))
    result = inspect_h5(files[1], dataset_paths=("/devices/ni/DO",))
    assert not result["tables"]
    assert result["compiled_sha256"] is None
    assert result["gaps"]
    assert _hashes((*files, outside)) == before
