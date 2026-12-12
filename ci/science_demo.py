"""Run the public model cases and preserve reproducible evidence."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


REPO = Path(__file__).resolve().parents[1]
EXAMPLES = REPO / "examples"
CASES = {
    "science/rabi": ("PASS", 0, "NUMERIC_AGREEMENT", True),
    "science/ramsey": ("PASS", 0, "NUMERIC_AGREEMENT", True),
    "science/ramsey-wrong-sign": ("FAIL", 1, "PHASE_MISMATCH", True),
    "science/ramsey-wait-unknown": ("UNKNOWN", 2, "PHASE_INPUT_MISSING", False),
    "science/control": ("PASS", 0, "ROBUST_TRANSFER_BOUND", False),
    "science/control-drift-counterexample": ("FAIL", 1, "TRANSFER_BOUND_EXCEEDED", False),
    "science/virtual-calibration": ("PASS", 0, "FINITE_VIRTUAL_VALIDATION", False),
    "science/virtual-calibration-misspecified": ("FAIL", 1, "VIRTUAL_VALIDATION_REFUTED", False),
    "spin_exchange/t1-single": ("PASS", 0, "FINITE_GRID_CERTIFIED", True),
    "spin_exchange/t2-peak": ("FAIL", 1, "ENCLOSURE_ABOVE_TOLERANCE", True),
    "spin_exchange/t3-inverse-conditional": ("UNKNOWN", 2, "CONDITIONAL_REVERSAL", False),
}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def replay(folder, *, command=None, overrides=None):
    folder = folder.resolve()
    source = folder / "case.json"
    before = sha256(source.read_bytes()).hexdigest()
    args = ["check", "case.json", "--out", "report", "--json"]
    env = {**os.environ, "PYTHONUTF8": "1", "OPENBLAS_NUM_THREADS": "1",
           "OMP_NUM_THREADS": "1", **(overrides or {})}
    if command is None:
        command = [sys.executable, "-m", "lab"]
        env["PYTHONPATH"] = os.pathsep.join(filter(None, (str(REPO/"src"), env.get("PYTHONPATH"))))
    process = subprocess.run([*command, *args], cwd=folder, env=env, stdin=subprocess.DEVNULL,
                             capture_output=True, encoding="utf-8", timeout=180, check=False)
    (folder/"stdout.json").write_text(process.stdout, encoding="utf-8")
    (folder/"stderr.txt").write_text(process.stderr, encoding="utf-8")
    save_json(folder/"run.json", {"command": [*command, *args],
                                  "actual_exit_code": process.returncode, "input_sha256": before})
    assert before == sha256(source.read_bytes()).hexdigest(), source
    report = json.loads(process.stdout)
    assert process.returncode == report["exit_code"]
    assert read_json(folder/"report/report.json") == report
    assert (folder/"report/index.html").is_file()
    return report


def prepare(name, folder):
    folder.mkdir(parents=True)
    original = (EXAMPLES/name).with_suffix(".json")
    shutil.copyfile(original, folder/"case.json")
    spec = read_json(original)["spec"]
    certificate = spec.get("certificate")
    if certificate:
        sidecar = folder/certificate
        sidecar.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original.parent/certificate, sidecar)


def assert_expected(report, case, folder):
    status, code, reason, proof = CASES[case]
    assert (report["overall"], report["exit_code"]) == (status, code), report
    assert report["findings"][0]["actual"]["reason"] == reason, report
    findings = {item["id"]: item for item in report["findings"]}
    assert findings["EMP-001"]["status"] == "NOT_RUN"
    assert (findings.get("LEAN-001", {}).get("status") == "PASS") == proof
    if proof:
        evidence = findings["LEAN-001"]["actual"]
        source = folder/"report"/evidence["proof_file"]
        assert sha256(source.read_bytes()).hexdigest() == evidence["obligation_sha256"]
        assert evidence["lean_version"] == "4.36.0"
        assert set(evidence["axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("--lab", type=Path)
    args = cli.parse_args()
    args.out.mkdir()
    command = [str(args.lab.resolve())] if args.lab else None
    results = []
    for case in CASES:
        name = Path(case).name
        folder = args.out/name
        prepare(case, folder)
        report = replay(folder, command=command)
        assert_expected(report, case, folder)
        findings = {item["id"]: item for item in report["findings"]}
        proof = (findings.get("LEAN-001", {}).get("actual") or {}).get("proof_file")
        results.append({"case": case, "overall": report["overall"], "exit_code": report["exit_code"],
                        "input": f"{name}/case.json", "report": f"{name}/report/index.html",
                        "proof": f"{name}/report/{proof}" if proof else None})
        print(f"{name} {report['overall']} {report['exit_code']}", flush=True)
    save_json(args.out/"summary.json", results)


if __name__ == "__main__":
    main()
