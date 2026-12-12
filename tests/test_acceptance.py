"""Black-box W03/W14 checks at the normal command boundary."""

from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest


REPO = Path(__file__).resolve().parents[1]
FIXTURES = REPO / "tests" / "fixtures" / "qa"
TIMING = (FIXTURES / "timing.py").read_text(encoding="utf-8")
PAPER = (FIXTURES / "rabi.txt").read_text(encoding="utf-8")


def cli(cwd, *args, expect=None, extra_env=None):
    env = {
        **os.environ,
        "PYTHONPATH": os.pathsep.join(filter(None, (str(REPO / "src"), os.getenv("PYTHONPATH")))),
        "PYTHONUTF8": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    env.update(extra_env or {})
    result = subprocess.run(
        [sys.executable, "-m", "lab", *map(str, args)],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )
    if expect is not None:
        assert result.returncode == expect, (args, result.stdout, result.stderr)
    return result


def formalize(tmp, source):
    dest = tmp / "结果 Project.lab"
    cli(tmp, "formalize", source, "--out", dest, expect=0)
    for entry in (
        "README.md", "project.json", "lock.json", "source/manifest.json", "gaps.json", "proofs/Model.lean",
    ):
        assert (dest / entry).is_file(), entry
    return dest


def check(tmp, project, *, expect, extra=(), env=None):
    result = cli(tmp, "check", project, "--json", *extra, expect=expect, extra_env=env)
    report = json.loads(result.stdout)
    assert report["exit_code"] == expect
    assert isinstance(report["findings"], list)
    if expect in (0, 1, 2):
        assert report["overall"] == {0: "PASS", 1: "FAIL", 2: "UNKNOWN"}[expect]
    else:
        assert report["technical"] in ("INVALID", "ERROR")
    return report


def mixed(tmp, *, end=40, document="pdf", calibrated=True, timing=None):
    study = tmp / "独立 输入"
    study.mkdir()
    if document == "pdf" and calibrated:
        shutil.copyfile(FIXTURES / "rabi.pdf", study / "paper.pdf")
    else:
        content = PAPER
        if not calibrated:
            content = "\n".join(line for line in content.splitlines() if not line.startswith("Pi time:"))
        (study / "paper.txt").write_text(content + "\n", encoding="utf-8")
    (study / "sequence.py").write_text(
        TIMING.replace("40 * tick", f"{end} * tick") if timing is None else timing,
        encoding="utf-8",
    )
    return study


@pytest.mark.parametrize("input_name", ["rabi.pdf", "timing.py"])
def test_standalone_material_generates_partial_project(tmp_path, input_name):
    src = tmp_path / input_name
    shutil.copyfile(FIXTURES / input_name, src)
    before = src.read_bytes()
    project = formalize(tmp_path, src)
    report = check(tmp_path, project, expect=2)
    assert any(f["status"] == "UNKNOWN" for f in report["findings"])
    assert src.read_bytes() == before


def test_complete_pdf_and_sequence_prove_bound_offline(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    first = check(tmp_path, project, expect=0)
    assert (project / "report" / "index.html").is_file()
    assert (project / "report" / "report.json").is_file()
    assert json.loads((project / "report" / "report.json").read_text(encoding="utf-8")) == first
    assert first["checked_scope"] == "FULL"
    by_id = {f["id"]: f for f in first["findings"]}
    assert all(by_id[key]["status"] == "PASS" for key in ("SOURCE-001", "TIME-001", "CTRL-002", "LEAN-001"))
    assert by_id["EMP-001"]["status"] == "NOT_RUN"
    audit = by_id["LEAN-001"]["actual"]
    assert audit["lean_version"] == (REPO / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    assert audit["declaration"] and audit["statement"]
    assert "sorryAx" not in audit["axioms"]
    for key in ("template_sha256", "obligation_sha256"):
        assert len(audit[key]) == 64
        int(audit[key], 16)
    binary = os.environ.get("LAB_LEAN_BIN") or shutil.which("lean")
    assert binary, "the fixture requires the pinned Lean executable"
    compiled = subprocess.run(
        [binary, str(project / "proofs" / "Model.lean")],
        cwd=REPO,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )
    assert compiled.returncode == 0, (compiled.stdout, compiled.stderr)
    assert check(tmp_path, project, expect=0) == first


def test_one_tick_error_has_valid_counterexample_and_origin(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path, end=41))
    report = check(tmp_path, project, expect=1)
    failure = next(f for f in report["findings"] if f["id"] == "CTRL-002")
    assert failure["status"] == "FAIL"
    witness = failure["witness"]
    assert (witness["w"], witness["p"]) == (31, 100), witness
    actual = Fraction(witness["w"], witness["p"])
    assert actual == Fraction(witness["theta_over_pi"]) > Fraction(61, 200)
    assert any(loc.get("line") == 4 for loc in failure["locations"]), failure
    assert any(f["status"] == "PASS" for f in report["findings"]), report
    detail = cli(tmp_path, "check", project, "--explain", failure["id"], expect=1)
    assert failure["id"] in detail.stdout and "sequence.py" in detail.stdout


def test_missing_calibration_remains_unknown(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path, document="text", calibrated=False))
    result = check(tmp_path, project, expect=2)
    assert any(f["status"] == "UNKNOWN" for f in result["findings"])
    assert all(f["status"] != "FAIL" for f in result["findings"])


def test_invalid_duplicate_keys_exit_three(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    target = project / "project.json"
    source = target.read_text(encoding="utf-8").strip()
    target.write_text('{"duplicate":false,"duplicate":true,' + source[1:], encoding="utf-8")
    check(tmp_path, project, expect=3)


def test_authored_fake_status_is_not_a_proof(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path, end=41))
    manifest = project / "project.json"
    data = json.loads(manifest.read_text(encoding="utf-8"))
    data["status"] = "PASS"
    manifest.write_text(json.dumps(data), encoding="utf-8")
    check(tmp_path, project, expect=3)


def test_check_rejects_untrusted_proof_view(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    model = project / "proofs" / "Model.lean"
    sentinel = tmp_path / "LEAN_EXECUTED_SENTINEL"
    original = model.read_text(encoding="utf-8")
    command = f'\n#eval IO.FS.writeFile "{sentinel.as_posix()}" "unexpected"\n'
    model.write_text(original + command, encoding="utf-8")
    report = check(tmp_path, project, expect=3)
    assert any("Model.lean" in f["message"] for f in report["findings"])
    assert not sentinel.exists()


def test_stale_source_snapshot_cannot_reuse_pass(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    check(tmp_path, project, expect=0)
    snapshots = list((project / "source").rglob("*.py"))
    assert len(snapshots) == 1
    snapshots[0].write_text(TIMING.replace("40 * tick", "41 * tick"), encoding="utf-8")
    result = cli(tmp_path, "check", project, "--json")
    report = json.loads(result.stdout)
    assert result.returncode in (2, 3), report
    assert report["overall"] != "PASS"


def test_input_script_is_never_executed(tmp_path):
    source = mixed(
        tmp_path,
        timing=(
            "from pathlib import Path\n"
            "Path('EXECUTED_SENTINEL').write_text('executed')\n"
            + TIMING
        ),
    )
    project = formalize(tmp_path, source)
    check(tmp_path, project, expect=2)
    assert not list(tmp_path.rglob("EXECUTED_SENTINEL"))


def test_reformalize_keeps_existing_project(tmp_path):
    source = mixed(tmp_path)
    project = formalize(tmp_path, source)
    before = (project / "project.json").read_bytes()
    cli(tmp_path, "formalize", source, "--out", project, expect=3)
    assert (project / "project.json").read_bytes() == before


def test_complete_project_without_lean_cannot_pass(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    report = check(
        tmp_path, project, expect=2,
        env={"LAB_LEAN_BIN": str(tmp_path / "nonexistent-lean")},
    )
    by_id = {f["id"]: f for f in report["findings"]}
    assert by_id["CTRL-002"]["status"] == "PASS"
    assert by_id["LEAN-001"]["status"] == "NOT_RUN"


def test_selected_check_preserves_partial_scope(tmp_path):
    project = formalize(tmp_path, mixed(tmp_path))
    report = check(tmp_path, project, expect=0, extra=("--only", "CTRL-002"))
    assert report["checked_scope"] == "PARTIAL"
    by_id = {f["id"]: f for f in report["findings"]}
    assert all(by_id[key]["status"] == "PASS" for key in ("SOURCE-001", "TIME-001", "CTRL-002"))
    assert "LEAN-001" not in by_id or by_id["LEAN-001"]["status"] == "NOT_RUN"


def test_bare_lean_cannot_be_mistaken_for_full_study(tmp_path):
    source = tmp_path / "Study.lean"
    source.write_text("theorem harmless : True := True.intro\n", encoding="utf-8")
    report = check(tmp_path, source, expect=2)
    assert report["checked_scope"] == "PARTIAL"


def test_empty_calibration_interval_is_invalid(tmp_path):
    source = mixed(tmp_path, document="text")
    (source / "paper.txt").write_text(PAPER.replace("[99, 101]", "[101, 99]"), encoding="utf-8")
    project = formalize(tmp_path, source)
    report = check(tmp_path, project, expect=3)
    assert any(f["id"] == "CTRL-002" and f["status"] == "INVALID" for f in report["findings"])
