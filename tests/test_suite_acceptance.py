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


def _run(tmp, inputs, expect, *, output="report"):
    script, shot, profile, expanded = inputs
    original = _hashes(inputs)
    env = {**os.environ, "PYTHONPATH": os.pathsep.join(
        p for p in (str(REPO / "src"), os.environ.get("PYTHONPATH")) if p),
        "PYTHONUTF8": "1"}
    completed = subprocess.run([
        sys.executable, "-m", "lab", "check", str(script), "--shot", str(shot),
        "--suite-profile", str(profile), "--globals", str(expanded),
        "--out", str(tmp / output), "--json",
    ], cwd=tmp, env=env, text=True, encoding="utf8",
        capture_output=True, timeout=30, check=False)
    assert completed.returncode == expect, (completed.stdout, completed.stderr)
    assert _hashes(inputs) == original
    report = json.loads(completed.stdout)
    assert report["exit_code"] == expect
    return report


def test_paired_compiled_equality_is_deterministic_and_read_only(tmp_path):
    files = _fixture(tmp_path)
    a = _run(tmp_path, files, 0, output="first")
    b = _run(tmp_path, files, 0, output="second")
    assert a["overall"] == "PASS"
    assert a == b


def test_first_difference_is_the_one_tick_digital_edge(tmp_path):
    report = _run(tmp_path, _fixture(tmp_path, source=SCRIPT.replace("100*tick", "101*tick")), 1)
    assert report["overall"] == "FAIL"
    item = report["first_mismatch"]
    assert item["channel"] == "gate"
    assert item["first_tick"] == 100
    assert "101" in json.dumps(item) and "100" in json.dumps(item)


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
