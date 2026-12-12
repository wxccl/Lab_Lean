"""Public CLI cases with manually specified timing and binomial oracles."""
from fractions import Fraction
import os
from pathlib import Path
import runpy
import subprocess

import pytest

REPO = Path(__file__).resolve().parents[1]
DEMO = runpy.run_path(str(REPO / "ci/gps_demo.py"))
EXPECTED = DEMO["read_json"](REPO / "examples/gps_wigner/expected.json")


def _find(report, id):
    return next(finding for finding in report["findings"] if finding["id"] == id)


def _data(report, id):
    actual = _find(report,id)["actual"]
    return actual.get("data") or actual


@pytest.mark.parametrize("case", EXPECTED)
def test_gps_end_to_end(case, tmp_path):
    run = tmp_path / case
    DEMO["prepare"](case, run)
    result = DEMO["replay"](run)
    DEMO["verify"](case, EXPECTED[case], result, run)
    match case:
        case "nominal" | "phase-wrap" | "rotated-readout":
            measurement = _data(result, "GPS-MEASURE")
            rotated = case=="rotated-readout"
            assert Fraction(measurement["parity"]) == Fraction(1 if rotated else -1, 2)
            assert Fraction(measurement["herald_fraction"]) == Fraction(1, 2)
            assert (measurement["even"], measurement["odd"]) == ((1200,400) if rotated else (400,1200))
            assert _find(result,"GPS-ALIGN")["status"] == "PASS"
            assert _find(result,"GPS-OBS")["status"] == "PASS"
            dynamics = _data(result,"GPS-DYNAMICS")
            oracle = {(0,0):Fraction(9,32),(0,1):Fraction(3,16),(0,2):Fraction(1,32),
                      (1,0):Fraction(1,8),(1,1):Fraction(3,8)}
            if rotated:
                oracle = {(h,2-h-s):p for (h,s),p in oracle.items()}
            for side in ("theory","reconstructed"):
                actual = {(row["H"],row["S"]):row["p"] for row in dynamics[side]["joint"]}
                for key in actual.keys() | oracle.keys():
                    assert actual.get(key,0) == pytest.approx(float(oracle.get(key,0)),abs=1e-12)
        case "one-tick" | "phase-sign" | "target-angle":
            assert _find(result,"GPS-ALIGN")["status"] == "FAIL"
            first = result["first_mismatch"]
            assert first["id"] == "GPS-ALIGN"
            witness = first["witness"]
            assert witness["operation"] == "MW3"
            if case == "one-tick":
                assert (witness["field"],witness["expected"],witness["actual"]) == (
                    "start_tick",11,12)
                assert witness["delta_tick"] == 1
                assert witness["payload_path"].startswith("/events/")
            if case == "phase-sign":
                assert (witness["field"],Fraction(witness["expected"]),
                        Fraction(witness["actual"])) == ("phase_turns",Fraction(1,8),Fraction(7,8))
                assert witness["payload_path"].startswith("/events/")
        case "swapped-hs":
            assert _find(result,"GPS-MEASURE")["status"] == "FAIL"
        case "wrong-manifold" | "wrong-pump-count":
            witness = result["first_mismatch"]["witness"]
            expected = ("manifold","F1","F2") if case=="wrong-manifold" else ("total_atoms",2,3)
            assert (witness["field"],witness["expected"],witness["actual"]) == expected
        case "observable-mismatch":
            assert _find(result,"GPS-ALIGN")["status"] == "PASS"
            assert _find(result,"GPS-OBS")["status"] == "FAIL"
            assert Fraction(_data(result,"GPS-MEASURE")["parity"]) == Fraction(1, 2)
        case "joint-only-mismatch":
            measurement = _data(result,"GPS-MEASURE")
            assert Fraction(measurement["parity"]) == Fraction(-1, 2)
            assert Fraction(measurement["herald_fraction"]) == Fraction(1, 2)
            assert _find(result,"GPS-OBS")["status"] == "FAIL"
        case "empty-herald":
            row = _find(result,"GPS-MEASURE")
            assert row["status"] == "UNKNOWN"
            assert _data(result,"GPS-MEASURE")["parity"] is None
        case "kernel-confusion":
            assert _find(result,"GPS-MEASURE")["status"] == "UNKNOWN"
        case "unpaired-readout":
            assert _find(result,"GPS-ALIGN")["status"] == "PASS"
            assert _find(result,"GPS-MEASURE")["status"] == "UNKNOWN"
            assert not DEMO["proof_paths"](result, run)
        case "field" | "stale-lock":
            assert _find(result,"GPS-SOURCE")["status"] == "UNKNOWN"
            assert not DEMO["proof_paths"](result, run)


def test_exported_conditional_count_proof_replays_in_pinned_lean(tmp_path):
    binary = os.environ.get("LAB_LEAN_BIN")
    if not binary:
        pytest.skip("pinned Lean binary must be exposed as LAB_LEAN_BIN for direct replay")
    run = tmp_path / "artifact"
    DEMO["prepare"]("nominal", run)
    result = DEMO["replay"](run)
    proofs = DEMO["verify"]("nominal", EXPECTED["nominal"], result, run)
    assert any("LabLean.Parity.CountClaim" in p.read_text(encoding="utf-8") for p in proofs)
    for proof in proofs:
        replay = subprocess.run([binary, str(proof)], cwd=run, capture_output=True,
                                timeout=30, check=False)
        assert replay.returncode == 0, replay.stdout + replay.stderr
