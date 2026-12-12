"""Run independent synthetic GPS cases; keep inputs, exits, report and proof."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


REPO = Path(__file__).resolve().parents[1]
FIXTURES = REPO / "examples" / "gps_wigner"
CODES = {"PASS": 0, "FAIL": 1, "UNKNOWN": 2, "INVALID": 3}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def checksums(folder):
    return {
        file.relative_to(folder).as_posix(): sha256(file.read_bytes()).hexdigest()
        for file in sorted(folder.rglob("*")) if file.is_file()
    }


def prepare(name, folder):
    shutil.copytree(FIXTURES / "nominal", folder)
    case = read_json(folder / "case.json")
    spec = case["spec"]
    inputs = {key: read_json(folder / spec[key])
              for key in ("target", "trace", "calibration", "readout")}
    readout, trace = inputs["readout"], inputs["trace"]
    mw3 = [event for event in trace["events"] if event["channel"] == "c02"]
    if name == "nominal":
        return
    if name == "swapped-hs":
        readout["herald_mode"], readout["signal_mode"] = "S", "H"
    elif name == "rotated-readout":
        next(op for op in inputs["target"]["operations"] if op["id"]=="READ")["angle_turns"] = "1/2"
        word = next(event for event in trace["events"]
                    if event["channel"]=="camera_rf" and event["kind"]=="amplitude_word")
        word["value"] = 1
        # A complete P/S exchange maps S to 2-H-S for the two surviving sectors.
        for row in readout["joint_counts"]:
            row["S"] = 2-row["H"]-row["S"]
        readout["joint_counts"].sort(key=lambda row:(row["H"],row["S"]))
    elif name in {"one-tick", "overlap", "stale-lock"}:
        offset = -3 if name == "overlap" else 1
        for event in mw3:
            event["tick"] += offset
        trace["events"].sort(key=lambda event: event["tick"])
    elif name == "phase-sign":
        word = next(event for event in mw3 if event["kind"] == "phase_word")
        word["value"] = 224
    elif name == "target-angle":
        next(op for op in inputs["target"]["operations"] if op["id"] == "MW3")["angle_turns"] = "1/5"
    elif name == "wrong-manifold":
        trace["manifold"] = "F2"
    elif name == "wrong-pump-count":
        trace["prepared_total"] = 3
    elif name == "phase-wrap":
        # Different raw reference origin but an identical physical phase.
        inputs["calibration"]["references"]["lo"]["origin_turns"] = 1
    elif name == "missing-calibration":
        inputs["calibration"]["channels"].pop("c02")
    elif name == "empty-herald":
        readout["joint_counts"] = [item for item in readout["joint_counts"] if item["H"] == 0]
    elif name == "kernel-confusion":
        readout["kernel"] = "oscillator-wigner"
    elif name == "unpaired-readout":
        readout["trace_sha256"] = "0" * 64
    elif name == "field":
        case["spec"]["mode"] = "field"
        save_json(folder / "case.json", case)
        return
    elif name == "observable-mismatch":
        # Preserve H=1 mass while interchanging the observed even/odd balance.
        readout["joint_counts"][-2]["count"] = 1200
        readout["joint_counts"][-1]["count"] = 400
    elif name == "joint-only-mismatch":
        readout["joint_counts"][0]["count"] -= 150
        readout["joint_counts"][2]["count"] += 150
    else:
        raise ValueError(f"no fixture mutation for {name}")
    save_json(folder / spec["trace"], trace)
    if name == "stale-lock":
        return
    readout["trace_sha256"] = ("0" * 64 if name == "unpaired-readout" else
                               sha256((folder / spec["trace"]).read_bytes()).hexdigest())
    for key, value in inputs.items():
        save_json(folder / spec[key], value)
    lock = {"schema_version": 1, "sha256": {
        key: sha256((folder / spec[key]).read_bytes()).hexdigest() for key in inputs
    }}
    save_json(folder / spec["lock"], lock)


def replay(folder, *, launcher=None, overrides=None):
    folder = folder.resolve()
    before = checksums(folder)
    command = [str(launcher.resolve())] if launcher else [sys.executable, "-m", "lab"]
    args = [*command, "check", "case.json", "--json", "--out", "report"]
    env = {**os.environ, "PYTHONUTF8": "1", "OPENBLAS_NUM_THREADS": "1",
           "OMP_NUM_THREADS": "1", **(overrides or {})}
    if not launcher:
        env["PYTHONPATH"] = os.pathsep.join(filter(None, (str(REPO / "src"), env.get("PYTHONPATH"))))
    completed = subprocess.run(args, cwd=folder, env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, encoding="utf-8", timeout=180, check=False)
    (folder / "stdout.json").write_text(completed.stdout, encoding="utf-8")
    (folder / "stderr.txt").write_text(completed.stderr, encoding="utf-8")
    save_json(folder / "run.json", {"command": args, "actual_exit_code": completed.returncode,
                                  "input_sha256": before})
    after = checksums(folder)
    assert before == {name: after[name] for name in before}, "an input changed during checking"
    assert completed.stdout, (completed.returncode, completed.stderr)
    result = json.loads(completed.stdout)
    assert result["exit_code"] == completed.returncode
    assert read_json(folder / "report/report.json") == result
    assert (folder / "report/index.html").is_file()
    return result


def proof_paths(report, folder):
    result = []
    for finding in report["findings"]:
        if finding.get("evidence_kind") != "LEAN" or finding.get("status") != "PASS":
            continue
        actual = finding["actual"]
        evidence = actual.get("data") or actual
        path = folder / "report" / evidence["proof_file"]
        assert path.parent == folder / "report"
        assert sha256(path.read_bytes()).hexdigest() == evidence["obligation_sha256"]
        assert set(evidence["axioms"]) <= {"Classical.choice", "propext", "Quot.sound"}
        result.append(path)
    return result


def verify(name, expected, report, folder):
    status = expected["status"]
    assert (report["overall"], report["exit_code"]) == (status, CODES[status]), (name, report)
    findings = {finding["id"]: finding for finding in report["findings"]}
    assert findings["EMP-001"]["status"] in {"NOT_RUN", "UNKNOWN"}
    proofs = proof_paths(report, folder)
    if expected.get("proof"):
        assert proofs, "the expected Lean proof is absent"
    return proofs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lab", type=Path)
    args = parser.parse_args()
    args.out.mkdir()
    results = []
    for case, expected in read_json(FIXTURES / "expected.json").items():
        folder = args.out / case
        prepare(case, folder)
        report = replay(folder, launcher=args.lab)
        proofs = verify(case, expected, report, folder)
        results.append({"case": case, "overall": report["overall"], "exit_code": report["exit_code"],
                        "input": f"{case}/case.json", "report": f"{case}/report/index.html",
                        "proofs": [f"{case}/report/{path.name}" for path in proofs]})
        print(f"{case} {report['overall']} {report['exit_code']}", flush=True)
    save_json(args.out / "summary.json", results)


if __name__ == "__main__":
    main()
