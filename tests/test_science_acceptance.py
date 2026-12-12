"""Check the public science interface using independent oracles."""
from fractions import Fraction
import math
import os
from pathlib import Path
import runpy
import subprocess

import pytest


REPO = Path(__file__).resolve().parents[1]
DEMO = runpy.run_path(str(REPO/"ci/science_demo.py"))


@pytest.mark.parametrize("case", DEMO["CASES"])
def test_science_cli_end_to_end(case, tmp_path):
    run = tmp_path/"case"
    DEMO["prepare"](case, run)
    result = DEMO["replay"](run)
    DEMO["assert_expected"](result, case, run)
    row = result["findings"][0]
    data = row["actual"]["data"]
    witness = row["witness"]
    match case:
        case "science/rabi":
            # f=300 Hz, detuning=-400 Hz, t=1/2000 s.
            # Exact vector length 500 Hz and angle factor sin(pi/4)^2.
            expected = Fraction(300**2, 300**2+400**2) * Fraction(1, 2)
            assert data["exposure_turns_squared"] == "1/16"
            assert data["analytic_probability"] == pytest.approx(float(expected))
            assert data["matrix_probability"] == pytest.approx(float(expected))
        case "science/ramsey":
            assert data["effective_phase_turns"] == "3/20"
            expected = (1+math.cos(math.tau*3/20))/2
            assert data["matrix_probability"] == pytest.approx(expected)
        case "science/ramsey-wrong-sign":
            assert (witness["actual_turns"],witness["expected_turns"]) == ("3/20","7/20")
            assert result["findings"][1]["actual"]["negated"] is True
        case "science/control-drift-counterexample":
            assert Fraction(witness["output"]) < Fraction(49,100)
        case "science/virtual-calibration":
            assert data["finite_truth_coverage"] == {"covered":2,"eligible":2}
        case "science/virtual-calibration-misspecified":
            assert Fraction(witness["error"]) > Fraction(witness["noise_bound"])
        case "spin_exchange/t1-single" | "spin_exchange/t2-peak":
            rows = data["rows"]
            assert [item["N"] for item in rows] == list(range(450,501))
            assert len(rows) == data["row_count"] == 51
            numeric = data["float_check"]["examples"][0]
            periods = 1 if case.endswith("t1-single") else 2
            prediction = 2 * math.sinh(math.tau*20*periods*.008)**2
            assert numeric["undepleted_atoms"] == pytest.approx(prediction)
            if periods == 1:
                assert all(0 <= row["relative_ppm"][0] <= row["relative_ppm"][1] <= 20000
                           for row in rows)
            else:
                assert witness["N"] == 450
                assert all(row["relative_ppm"][0] > 20000 for row in rows)


def test_unavailable_lean_leaves_numeric_result_but_no_proof(tmp_path):
    run = tmp_path/"no-lean"
    DEMO["prepare"]("science/rabi", run)
    result = DEMO["replay"](run, overrides={"LAB_LEAN_BIN": str(tmp_path/"missing.exe")})
    findings = {item["id"]:item for item in result["findings"]}
    assert (result["overall"], result["exit_code"]) == ("UNKNOWN",2)
    assert findings["DRIVE-001"]["status"] == "PASS"
    assert findings["LEAN-001"]["status"] == "NOT_RUN"
    assert not list((run/"report").glob("*.lean"))


def test_emitted_proof_is_directly_replayable_and_detects_mutation(tmp_path):
    binary = os.environ.get("LAB_LEAN_BIN")
    if not binary:
        pytest.skip("direct replay requires the pinned executable in LAB_LEAN_BIN")
    run = tmp_path/"artifact"
    DEMO["prepare"]("science/rabi", run)
    report = DEMO["replay"](run)
    proof = run/"report"/report["findings"][1]["actual"]["proof_file"]
    replay = subprocess.run([binary, str(proof)], cwd=run, capture_output=True,
                            timeout=30, check=False)
    assert replay.returncode == 0, replay.stdout + replay.stderr
    source = proof.read_text(encoding="utf-8")
    original = "LabLean.Drive.RabiExposure (300) (1) (1) (2000) (-400) (1) (1) (16)"
    assert original in source
    corrupt = run/"Corrupt.lean"
    corrupt.write_text(source.replace(original, original.replace("(16)", "(17)")),
                       encoding="utf-8")
    replay = subprocess.run([binary, str(corrupt)], cwd=run, capture_output=True,
                            timeout=30, check=False)
    assert replay.returncode != 0
    assert b"is false" in replay.stdout + replay.stderr


def test_mutated_spin_certificate_is_not_authenticated(tmp_path):
    run = tmp_path/"mutated"
    DEMO["prepare"]("spin_exchange/t1-single", run)
    case = DEMO["read_json"](run/"case.json")
    case["spec"]["certificate"] = "claimed.json"
    DEMO["save_json"](run/"case.json",case)
    DEMO["save_json"](run/"claimed.json", [{"N":450,"relative_ppm":[0,0]}])
    result = DEMO["replay"](run)
    row = result["findings"][0]
    assert (result["overall"],result["exit_code"]) == ("FAIL",1)
    assert row["actual"]["reason"] == "CERTIFICATE_MISMATCH"
    assert not list((run/"report").glob("*.lean"))
