from hashlib import sha256
import json
from pathlib import Path

from lab.cli import main


def _save(path, value):
    path.write_bytes(json.dumps(value).encode("utf-8"))
    return sha256(path.read_bytes()).hexdigest()


def _study(directory):
    base = Path(__file__).parent / "fixtures" / "qa"
    manifest = {"schema_version": 1, "profile": "study-v1", "id": "demo", "coverage": "declared",
                "sources": {}, "experiments": []}
    materials = {"P": ("paper.txt", (base / "rabi.txt").read_bytes()),
                 "G1": ("correct.py", b"gate.go_high(10*tick)\ngate.go_low(40*tick)\n"),
                 "G2": ("incorrect.py", b"gate.go_high(10*tick)\ngate.go_low(41*tick)\n")}
    for sid, (name, data) in materials.items():
        (directory / name).write_bytes(data)
        manifest["sources"][sid] = {"path": name, "sha256": sha256(data).hexdigest()}
    for index in (1, 2):
        run = {"id": "R", "kind": "rabi-square-v1", "inputs": {"paper": "P", "sequence": f"G{index}"},
               "binding": {"model_line": 3, "goal_line": 4, "calibration_line": 5,
                           "channel": "gate", "clock": "ticks"},
               "target": {"quantity": "theta_over_pi", "nominal": "3/10", "tolerance": "1/200",
                          "quantifier": "forall"},
               "require": ["SOURCE-001"]}
        manifest["experiments"].append({"id": f"E{index}", "runs": [run]})
    return manifest


def _build(directory, manifest, capsys):
    frozen, validated = directory / "scope.json", directory / "study.lab"
    expected = _save(frozen, manifest)
    assert main(["formalize", str(frozen), "--out", str(validated)]) == 0
    capsys.readouterr()
    return validated, expected


def _check(directory, capsys, *arguments):
    code = main(["check", str(directory), "--json", *arguments])
    payload = json.loads(capsys.readouterr().out)
    assert code == payload["exit_code"]
    return payload


def test_study_cannot_drop_minimum_obligations(tmp_path, capsys):
    project, digest = _build(tmp_path, _study(tmp_path), capsys)
    report = _check(project, capsys, "--expect-sha256", digest)
    assert report["overall"] == "FAIL", report
    assert report["runs"][1]["first_mismatch"]["id"] == "E2.R.CTRL-002"
    assert "E2.R.CTRL-002" in report["required"]
    assert report["runs"][1]["first_mismatch"]["witness"]["p"] == 100
    assert report["acceptance"]["eligible"] is False


def test_manifest_binding_rejects_edited_candidate_and_independently_approved_hash(tmp_path, capsys):
    project, digest = _build(tmp_path, _study(tmp_path), capsys)
    case = project / "cases" / "0001.json"
    candidate = json.loads(case.read_bytes())
    candidate["run"]["target"]["tolerance"] = "1"
    _save(case, candidate)
    report = _check(project, capsys, "--expect-sha256", digest)
    assert report["overall"] == "INVALID", report
    assert report["runs"][0]["overall"] == "INVALID"
    frozen = project / "study.json"
    original = json.loads(frozen.read_bytes())
    original["experiments"].pop()
    _save(frozen, original)
    report = _check(project, capsys, "--expect-sha256", digest)
    assert report["overall"] == "INVALID", report
    assert report["acceptance"]["reasons"] == ["SCOPE_DIGEST_MISMATCH"]


def test_stale_source_has_specific_unresolved_instance(tmp_path, capsys):
    project, digest = _build(tmp_path, _study(tmp_path), capsys)
    (project / "source" / "incorrect.py").write_text("new file", encoding="utf-8")
    report = _check(project, capsys, "--expect-sha256", digest)
    assert report["overall"] == "UNKNOWN", report
    assert report["runs"][1]["overall"] == "UNKNOWN"
    issue = next(row for row in report["findings"] if row["id"] == "E2.R.SOURCE-001")
    assert issue["actual"] == {"G2": "STALE_SOURCE"}


def test_binding_check_catches_a_generated_and_rebuilt_wrong_locator(tmp_path, capsys, monkeypatch):
    from lab import formalize

    original = formalize.bound_fields

    def wrong_locator(*args, **kwargs):
        facts = original(*args, **kwargs)
        facts["calibration"]["location"]["line"] += 1
        return facts

    monkeypatch.setattr(formalize, "bound_fields", wrong_locator)
    project, digest = _build(tmp_path, _study(tmp_path), capsys)
    report = _check(project, capsys, "--expect-sha256", digest)
    assert report["overall"] == "INVALID"
    assert report["acceptance"]["eligible"] is False
    assert [row["id"] for row in report["findings"]] == ["E1.R.SOURCE-001", "E2.R.SOURCE-001"]
