"""Run public, independently designed W23–W24 acceptance cases."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
FIXTURES = Path(__file__).resolve().parent


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, content):
    path.write_text(json.dumps(content, ensure_ascii=False, indent=2) + "\n",
                    encoding="utf-8")


def run_case(name, target, *, command=None, plan=None):
    target = Path(target).resolve()
    target.mkdir()
    source = target / "batch.json"
    if plan is None:
        source.write_bytes((FIXTURES / f"{name}.json").read_bytes())
    else:
        write_json(source, plan)
    source_digest = sha256(source.read_bytes()).hexdigest()
    args = ["check", "batch.json", "--out", "report", "--json"]
    prefix = command if command else [sys.executable, "-m", "lab"]
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    if not command:
        env["PYTHONPATH"] = os.pathsep.join(filter(None, (
            str(REPO / "src"), env.get("PYTHONPATH"),
        )))
    completed = subprocess.run(
        [*prefix, *args], cwd=target, env=env, stdin=subprocess.DEVNULL,
        text=True, encoding="utf-8", capture_output=True, timeout=30, check=False,
    )
    (target / "stdout.json").write_text(completed.stdout, encoding="utf-8")
    (target / "stderr.txt").write_text(completed.stderr, encoding="utf-8")
    write_json(target / "run.json", {
        "command": [*prefix, *args],
        "replay": ["lab", *args],
        "actual_exit_code": completed.returncode,
        "input_sha256": source_digest,
    })
    if sha256(source.read_bytes()).hexdigest() != source_digest:
        raise AssertionError(f"{name}: the CLI modified its input")
    if completed.returncode not in {0, 1, 2} or not completed.stdout:
        raise AssertionError((name, completed.returncode, completed.stdout, completed.stderr))
    report = json.loads(completed.stdout)
    assert report["exit_code"] == completed.returncode, name
    assert read_json(target / "report" / "report.json") == report, name
    assert (target / "report" / "index.html").is_file(), name
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("--lab", type=Path, help="Use this installed lab executable")
    args = cli.parse_args()
    target = args.out.resolve()
    target.mkdir()
    command = [str(args.lab.resolve())] if args.lab else None
    results = []
    for name, expected in read_json(FIXTURES / "expected.json").items():
        report = run_case(name, target / name, command=command)
        assert report["exit_code"] == expected["code"], (name, report)
        assert report["overall"] == expected["overall"], (name, report)
        results.append({"case": name, "exit_code": report["exit_code"],
                        "overall": report["overall"],
                        "root_causes": report["root_causes"],
                        "report": f"{name}/report/index.html"})
        print(f"{name} {report['overall']} {report['exit_code']}")
    write_json(target / "summary.json", results)


if __name__ == "__main__":
    main()
