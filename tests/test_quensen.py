"""Test artifacts here are test doubles. No kernel attestation is manufactured."""

from hashlib import sha256
import json
from pathlib import Path

import pytest

from lab.cli import main
from lab.check.report import report_html, terminal
from lab.contract import write_json
from lab.science import quensen
from lab.science.verify import evaluate_science
from lab.study import check_study, generate_study


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def make_case(directory, scope="verified-math"):
    path = directory / "case.json"
    case = {"schema_version": 1, "profile": "science-v1", "kind": quensen.KIND, "spec": {"scope": scope}}
    write_json(path, case)
    return path, case


def make_study(directory, scope="verified-math", *, bind_paper=True):
    source, _ = make_case(directory, scope)
    pdf = directory / "paper.pdf"
    inputs = {"case": "Case"}
    if bind_paper:
        inputs["paper"] = "Paper"
    manifest = directory / "study.json"
    write_json(manifest, {"schema_version": 1, "profile": "study-v1", "id": "quensen-test", "coverage": "declared",
                          "sources": {"Case": {"path": source.name, "sha256": digest(source)},
                                      "Paper": {"path": pdf.name, "sha256": digest(pdf)}},
                          "experiments": [{"id": "Paper", "runs": [{"id": "Review", "kind": "science-v1",
                                            "inputs": inputs, "require": ["E28-SEM"]}]}]})
    return manifest


@pytest.fixture
def replay_fixture(tmp_path, monkeypatch):
    install = tmp_path / "installed-checker"
    proof = tmp_path / "QuensenProof"
    bundle = proof / quensen.PROOF_RELEASE
    project = tmp_path / "candidate"
    for folder in (install, proof, bundle, project):
        folder.mkdir()
    monkeypatch.setattr(quensen, "INSTALL_ROOT", install)
    monkeypatch.setattr(quensen, "PROOF_ROOT", proof)
    lean = tmp_path / "lean.exe"
    lean.write_bytes(b"test-double compiler file, deliberately non-executable")
    paper = project / "paper.pdf"
    paper.write_bytes(b"%PDF-1.0 test-double paper bytes")
    monkeypatch.setattr(quensen, "PAPER_SHA256", digest(paper))
    lock = {"status": "kernel_checked", "lean_sha256": digest(lean), "paper_sha256": digest(paper),
            "sources": {}, "objects": {}, "axioms": {}}
    for target in quensen.MATH.values():
        for key, suffix in (("sources", ".lean"), ("objects", ".olean")):
            artifact = bundle / (target.module + suffix)
            artifact.write_text(f"synthetic evidence {artifact.name}", encoding="utf-8")
            lock[key][artifact.name] = digest(artifact)
        lock["axioms"][target.declaration] = ["propext"]
        for declaration in target.supporting:
            lock["axioms"][declaration] = ["propext"]
    locked = bundle / quensen.LOCK_NAME
    lock.update(check_exit=0, version="Lean (version 4.36.0, test double)",
                modules=len(lock["sources"]), declarations=len(lock["axioms"]), upstream="1"*64)
    index = install / "test-index.json"
    write_json(index, {k: lock[k] for k in ("paper_sha256", "sources", "axioms", "upstream")})
    monkeypatch.setattr(quensen, "INDEX", index)
    write_json(locked, lock)
    return project, lean, locked


def test_only_checker_pin_confers_fixed_scope(replay_fixture):
    project, lean, lock = replay_fixture
    case_path, case = make_case(project)
    # Copying a claimed lock or a pin into the untrusted study changes nothing.
    (project / lock.name).write_bytes(lock.read_bytes())
    write_json(project / quensen.TRUST_NAME, {"lock_sha256": digest(lock), "lean_exe": str(lean)})
    first, _, _ = evaluate_science(case_path, case)
    assert first["exit_code"] == 2
    assert first["first_blocker"] == "QUENSEN-LOCK"
    assert not any(row["status"] == "PASS" and row["id"] in quensen.MATH for row in first["findings"])

    quensen.install_pin(digest(lock), lean)
    second, proof_file, proof_text = evaluate_science(case_path, case)
    assert second["exit_code"] == 0
    assert proof_file is None and proof_text is None
    statuses = {row["id"]: row["status"] for row in second["findings"]}
    assert statuses["E28-SEM"] == "PASS"
    assert statuses["E22-GENERAL"] == statuses["HARDWARE"] == "UNKNOWN"


def test_packaged_index_matches_public_sources_and_targets():
    root = Path(__file__).resolve().parents[1] / "proofs" / "quensen"
    index = json.loads(quensen.INDEX.read_text(encoding="utf8"))
    assert digest(root / "lake-manifest.json") == index["upstream"]
    assert index["paper_sha256"] == quensen.PAPER_SHA256
    assert len(index["sources"]) == 72 and len(index["axioms"]) == 674
    assert {p.name: digest(p) for p in (root / "src").glob("*.lean")} == index["sources"]
    assert all(set(v) <= quensen.ALLOWED_AXIOMS for v in index["axioms"].values())
    for target in quensen.MATH.values():
        assert target.module + ".lean" in index["sources"]
        assert {target.declaration, *target.supporting} <= index["axioms"].keys()


@pytest.mark.parametrize("tamper", ["upstream", "check_exit", "extra_axiom", "source"])
def test_independent_digest_alone_cannot_replace_release_index(replay_fixture, tamper):
    _, lean, lock = replay_fixture
    payload = json.loads(lock.read_text(encoding="utf8"))
    if tamper == "source":
        source = lock.parent / "Global.lean"
        source.write_bytes(b"another theorem with the same name")
        payload["sources"][source.name] = digest(source)
    elif tamper == "extra_axiom":
        payload["axioms"]["Register.global1"].append("Quot.sound")
    elif tamper == "upstream":
        payload[tamper] = "a" * 64
    else:
        del payload[tamper]
    write_json(lock, payload)
    with pytest.raises(ValueError, match="发行版|退出码"):
        quensen.install_pin(digest(lock), lean)


def test_absent_pdf_is_unknown_even_when_pinned(replay_fixture):
    project, lean, lock = replay_fixture
    quensen.install_pin(digest(lock), lean)
    path, case = make_case(project)
    (project / "paper.pdf").unlink()
    result, _, _ = evaluate_science(path, case)
    assert result["exit_code"] == 2
    assert result["first_blocker"] == "QUENSEN-PAPER"


@pytest.mark.parametrize("key", ["lock", "source", "object", "lean"])
def test_drift_blocks_replay(replay_fixture, key):
    project, lean, lock = replay_fixture
    quensen.install_pin(digest(lock), lean)
    path, case = make_case(project)
    changed = {"lock": lock, "source": lock.parent / "Global.lean", "object": lock.parent / "Global.olean", "lean": lean}[key]
    with changed.open("ab") as stream:
        stream.write(b"changed")
    result, _, _ = evaluate_science(path, case)
    assert result["exit_code"] == 2
    assert result["first_blocker"] == "QUENSEN-LOCK"


def test_nonstandard_axiom_and_pin_mismatch_fail_closed(replay_fixture):
    _, lean, lock = replay_fixture
    payload = json.loads(lock.read_text(encoding="utf-8"))
    payload["axioms"]["Register.global1"].append("sorryAx")
    write_json(lock, payload)
    with pytest.raises(ValueError, match="摘要不符"):
        quensen.install_pin("a" * 64, lean)
    with pytest.raises(ValueError, match="有效公理"):
        quensen.install_pin(digest(lock), lean)


def test_round1_lock_and_artifacts_are_never_substituted(replay_fixture):
    _, lean, lock = replay_fixture
    parent = lock.parent.parent
    for path in lock.parent.iterdir():
        (parent / path.name).write_bytes(path.read_bytes())
    (lock.parent / "DepthTenInterval.olean").unlink()
    with pytest.raises(FileNotFoundError, match="DepthTenInterval.olean"):
        quensen.install_pin(digest(lock), lean)


def test_point_math_pass_has_distinct_formula_outcome(replay_fixture):
    project, lean, lock = replay_fixture
    quensen.install_pin(digest(lock), lean)
    path, case = make_case(project, "full")
    report, _, _ = evaluate_science(path, case)
    rows = {row["id"]: row for row in report["findings"]}
    domain = rows["E22-N12-K10-DOMAIN"]
    interval = rows["E23-N12-K10-ORIGINAL"]
    assert domain["status"] == "PASS" and domain["formula_status"] == "NOT_APPLICABLE"
    assert domain["actual"]["original_formula"]["u"] == "-41/108"
    assert interval["status"] == "PASS" and interval["formula_status"] == "APPLICABLE"
    assert interval["actual"]["original_formula"]["witness_status"] == "NO_VIOLATION"
    assert interval["actual"]["original_formula"]["excludes_k_producibility"] is False
    assert interval["actual"]["original_formula"]["original_rhs_interval"] == ["3/125", "49/2000"]
    assert "Quensen.DepthTen.eq23_separation_margin" in interval["actual"]["supporting_declarations"]
    scoped_proofs = {
        "E23-EVEN-NEAR-TOTAL": "original23_even_near_total",
        "E23-N12-K10-ALL-DOMAIN": "original23_twelve_ten",
        "E22-N12-K10-LOW-DOMAIN": "original22_twelve_ten_low",
    }
    for claim, theorem in scoped_proofs.items():
        assert rows[claim]["status"] == "PASS"
        assert rows[claim]["actual"]["declaration"] == f"Quensen.ExactNear.{theorem}"
    assert rows["E22-GENERAL"]["status"] == rows["E23-GENERAL"]["status"] == "UNKNOWN"
    assert report["exit_code"] == 2
    assert "<dt>原判据状态</dt><dd>NOT_APPLICABLE</dd>" in report_html(report)
    assert "原判据状态  NOT_APPLICABLE" in terminal(report, domain["id"])


def test_missing_point_margin_is_not_replayed_as_pass(replay_fixture):
    _, lean, lock = replay_fixture
    payload = json.loads(lock.read_text(encoding="utf-8"))
    del payload["axioms"]["Quensen.DepthTen.eq23_separation_margin"]
    write_json(lock, payload)
    with pytest.raises(ValueError, match="eq23_separation_margin"):
        quensen.install_pin(digest(lock), lean)


def test_native_rejects_policy_fields_and_other_paper(replay_fixture):
    project, _, _ = replay_fixture
    path, case = make_case(project)
    case["spec"]["lean"] = "arbitrary input is never executed"
    with pytest.raises(ValueError, match="scope"):
        evaluate_science(path, case)
    case["spec"].pop("lean")
    (project / "paper.pdf").write_bytes(b"another edition")
    with pytest.raises(ValueError, match="PDF.*SHA-256"):
        evaluate_science(path, case)


def test_study_scope_and_minimal_variant(replay_fixture, capsys):
    project, lean, lock = replay_fixture
    quensen.install_pin(digest(lock), lean)
    manifest = make_study(project)
    output = project / "study.lab"
    assert main(["formalize", str(manifest), "--out", str(output)]) == 0
    assert main(["check", str(output), "--expect-sha256", digest(manifest), "--json"]) == 0
    report = json.loads(capsys.readouterr().out.splitlines()[-1])
    assert report["acceptance"]["eligible"]
    row = next(r for r in report["findings"] if r["id"] == "Paper.Review.E28-SEM")
    assert row["locations"] == [{"source_id": "Paper", "page": 11}]
    assert check_study(output)["exit_code"] == 2

    full_manifest = make_study(project, "full")
    assert check_study(output, digest(full_manifest))["exit_code"] == 3
    full_output = project / "full.lab"
    full_output.mkdir()
    generate_study(full_manifest, full_output)
    full = check_study(full_output, digest(full_manifest))
    assert full["exit_code"] == 2
    assert full["first_blocker"] == "Paper.Review.E22-GENERAL"
    assert "Paper.Review.MATCHED-STATE" in full["acceptance"]["missing"]

    manifest = make_study(project, bind_paper=False)
    bad = project / "bad.lab"
    bad.mkdir()
    with pytest.raises(ValueError, match="分别绑定"):
        generate_study(manifest, bad)
