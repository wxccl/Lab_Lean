"""Run the installed CLI on the public synthetic W14 material."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


FIXTURES = Path(__file__).resolve().parents[1] / "tests" / "fixtures" / "qa"


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--lab", help="path to the installed lab command")
    parser.add_argument("--fixture-dir", type=Path, default=FIXTURES)
    return parser.parse_args()


def invoke(command, args, directory, expected):
    result = subprocess.run([*command, *args], cwd=directory, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True, encoding="utf-8",
                            env={**os.environ, "PYTHONUTF8": "1"}, timeout=60)
    if result.returncode != expected:
        raise RuntimeError(f"{args} returned {result.returncode}, expected {expected}\n"
                           f"{result.stdout}\n{result.stderr}")
    return result


def main():
    options = parse_args()
    output = options.out.resolve()
    output.mkdir()
    command = [options.lab] if options.lab else [sys.executable, "-m", "lab"]
    fixtures = options.fixture_dir.resolve()
    inputs = output / "inputs"
    inputs.mkdir()
    shutil.copyfile(fixtures / "rabi.pdf", inputs / "rabi.pdf")
    shutil.copyfile(fixtures / "timing.py", inputs / "timing.py")
    for label in ("good", "one-tick", "missing-cal", "invalid"):
        folder = inputs / label
        folder.mkdir()
        script = (fixtures / "timing.py").read_text(encoding="utf-8")
        if label == "one-tick":
            if "40 * tick" not in script:
                raise RuntimeError("timing fixture changed")
            script = script.replace("40 * tick", "41 * tick")
        (folder / "timing.py").write_text(script, encoding="utf-8")
        if label == "missing-cal":
            text = (fixtures / "rabi.txt").read_text(encoding="utf-8")
            lines = [line for line in text.splitlines() if not line.startswith("Pi time:")]
            (folder / "paper.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        else:
            shutil.copyfile(fixtures / "rabi.pdf", folder / "rabi.pdf")

    cases = [
        ("pdf-only", "inputs/rabi.pdf", 2),
        ("code-only", "inputs/timing.py", 2),
        ("good", "inputs/good", 0),
        ("one-tick", "inputs/one-tick", 1),
        ("missing-cal", "inputs/missing-cal", 2),
        ("invalid", "inputs/invalid", 3),
    ]
    log = []
    summary = []
    for label, source, expected in cases:
        name = label + ".lab"
        gen = invoke(command, ["formalize", source, "--out", name], output, 0)
        if label == "invalid":
            (output / name / "project.json").write_text('{"x":1,"x":2}\n', encoding="utf-8")
        raw = invoke(command, ["check", name, "--json"], output, expected)
        report = json.loads(raw.stdout)
        args = ["check", name]
        if label in {"good", "one-tick", "missing-cal"}:
            args += ["--explain", "CTRL-002"]
        plain = invoke(command, args, output, expected)
        log.extend([f'lab formalize {source} --out {name}  [exit {gen.returncode}]',
                    gen.stdout.rstrip().replace(str(output) + os.sep, ""),
                    f'lab {" ".join(args)}  [exit {plain.returncode}]',
                    plain.stdout.rstrip().replace(str(output) + os.sep, ""), ""])
        summary.append({"case": label, "state": report["overall"], "exit": raw.returncode,
                        "findings": [{k: row[k] for k in ("id", "status", "message")}
                                     for row in report["findings"]]})
    (output / "terminal.txt").write_text("\n".join(log) + "\n", encoding="utf-8")
    (output / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2)
                                         + "\n", encoding="utf-8")
    for row in summary:
        print(f"{row['case']} {row['state']} {row['exit']}")


if __name__ == "__main__":
    main()
