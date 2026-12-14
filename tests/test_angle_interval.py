"""Generalized angle certificates, including exact arithmetic and audit faults."""
from fractions import Fraction
from hashlib import sha256

import pytest

from lab.check import _angle, _lean, lean


def facts(width, lo, hi, target, tolerance):
    location = {"source_id": "S001", "line": 1}
    return {
        "pulse": {
            "start": 10, "end": 10 + width,
            "on_location": location, "off_location": location,
        },
        "goal": {
            "nominal": str(target), "tolerance": str(tolerance),
            "location": location, "model_location": location,
        },
        "calibration": {"lo": lo, "hi": hi, "location": location},
    }


def test_endpoint_algorithm_matches_exact_enumeration():
    intervals = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0)),
                 (Fraction(3, 10), Fraction(1, 200)), (Fraction(1, 2), Fraction(1, 3)),
                 (Fraction(1, 3), Fraction(2, 3)), (Fraction(1), Fraction(1, 10))]
    for lo in range(1, 9):
        for hi in range(lo, 9):
            for width in range(1, 11):
                for target, tolerance in intervals:
                    project = facts(width, lo, hi, target, tolerance)
                    enumerated = [p for p in range(lo, hi + 1)
                                  if abs(Fraction(width, p) - target) > tolerance]
                    result, _ = _angle(project, {"status": "PASS"})
                    assert result["status"] == ("FAIL" if enumerated else "PASS")
                    if enumerated:
                        assert result["witness"]["p"] in enumerated


@pytest.mark.parametrize(
    "width,lo,hi,target,tolerance,expected",
    [(50, 100, 100, Fraction(1, 2), 0, "PASS"),
     (51, 100, 100, Fraction(1, 2), 0, "FAIL"),
     (1, 1, 4, Fraction(1, 3), Fraction(2, 3), "PASS"),
     (4, 4, 5, Fraction(9, 10), Fraction(1, 10), "PASS"),
     (1, 0, 4, Fraction(1, 3), Fraction(2, 3), "INVALID")],
)
def test_parameterized_lean_obligation(width, lo, hi, target, tolerance, expected):
    project = facts(width, lo, hi, target, tolerance)
    finding, obligation = _angle(project, {"status": "PASS"})
    assert finding["status"] == expected
    if expected == "INVALID":
        assert obligation is None
    else:
        proof = _lean(finding, obligation, project)
        assert proof["status"] == "PASS", proof
        assert proof["actual"]["statement"] == (
            "refutes_valid" if expected == "FAIL" else "proves_valid"
        )
        source = proof["proof_source"]
        assert sha256(source.encode("utf8")).hexdigest() == proof["actual"]["obligation_sha256"]


@pytest.mark.parametrize("fault", ["wrong_type", "extra_axiom"])
def test_parameterized_lean_rejects_corrupt_obligation(monkeypatch, fault):
    def corrupt(*args):
        if fault == "wrong_type":
            declaration = "theorem obligation : True := True.intro"
        else:
            proposition = "LabLean.Angle.RationalValid 1 2 1 2 50 100 100"
            declaration = (
                f"axiom unapproved : {proposition}\n"
                f"theorem obligation : {proposition} := unapproved"
            )
        return f"namespace LabLeanGenerated\n{declaration}\nend LabLeanGenerated\n#print axioms {lean.OBLIGATION}\n"

    monkeypatch.setattr(lean, "_rational_application", corrupt)
    project = facts(50, 100, 100, Fraction(1, 2), 0)
    finding, obligation = _angle(project, {"status": "PASS"})
    proof = _lean(finding, obligation, project)
    assert proof["status"] == "UNKNOWN"
    assert proof["actual"]["proof_status"] == "FAIL"
    assert "proof_source" not in proof
    if fault == "extra_axiom":
        assert "LabLeanGenerated.unapproved" in proof["actual"]["axioms"]
    else:
        assert "type mismatch" in proof["actual"]["diagnostic"].lower()


def test_missing_lean_leaves_angle_unproved(monkeypatch, tmp_path):
    monkeypatch.setenv("LAB_LEAN_BIN", str(tmp_path / "missing-lean"))
    project = facts(50, 100, 100, Fraction(1, 2), 0)
    finding, obligation = _angle(project, {"status": "PASS"})
    proof = _lean(finding, obligation, project)
    assert finding["status"] == "PASS"
    assert proof["status"] == "NOT_RUN"
    assert "proof_source" not in proof
