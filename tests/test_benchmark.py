"""Independent scoring and manifest validation for the release benchmark."""
import importlib.util
import json
from pathlib import Path
import sys

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"benchmark"))
try:
    spec = importlib.util.spec_from_file_location("rating39", ROOT/"benchmark/evaluate.py")
    rating = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rating)
finally:
    sys.path.pop(0)


def write(path, obj):
    path.write_text(json.dumps(obj),encoding="utf-8")
    return path


def case(identifier, split, input, family, origins):
    return {"id":identifier,"split":split,"source_kind":"paper","command":"formalize-check",
            "input":input,"family":family,"origins":origins}


def test_field_matching_includes_physical_origin_and_strict_numeric_types():
    project = {"sources":[{"id":"S001","path":"source/study/paper.txt"}],
               "goal":{"nominal":"3/10","tolerance":"1/200","location":{"source_id":"S001","line":3}},
               "calibration":{"lo":True}}
    labels = {"goal.nominal":{"value":"3/10","location":{"path":"study/paper.txt","line":4}},
              "calibration.lo":{"value":1}}
    rows = {row["field"]:row for row in rating.score_fields(project,labels,
            {"goal.nominal","goal.tolerance","calibration.lo","pulse.start"})}
    assert rows["goal.nominal"]["value_match"] and not rows["goal.nominal"]["correct"]
    assert rows["goal.nominal"]["location"] == {"path":"study/paper.txt","line":3}
    assert rows["goal.tolerance"]["emitted"] and not rows["goal.tolerance"]["required"]
    assert not rows["calibration.lo"]["correct"]
    assert "pulse.start" not in rows


def test_model_is_scored_at_its_own_declaration():
    project = {"goal": {"model": "square", "location": {"line": 1}, "model_location": {"line": 2}}}
    labels = {"goal.model": {"value": "square", "location": {"line": 2}}}
    assert rating.score_fields(project, labels, labels)[0]["correct"]


def test_later_false_pass_blocks_release_even_on_noncritical_case(tmp_path, monkeypatch):
    source = tmp_path / "input.txt"
    source.write_text("sample", encoding="utf-8")
    item = case("demo", "dev", source.name, "family", ["origin"])
    item["command"] = "check"
    manifest = write(tmp_path / "dev.json", {"schema_version": 1, "cases": [item]})
    gold = write(tmp_path / "gold.json", {"schema_version": 1, "cases": {"demo": {"verdict": "FAIL"}}})
    trials = iter([(1, "FAIL"), (0, "PASS")])

    def invoke(*args):
        code, verdict = next(trials)
        return code, json.dumps({"overall": verdict, "exit_code": code})

    monkeypatch.setattr(rating, "invoke", invoke)
    score = rating.evaluate(manifest, gold, tmp_path / "out", executable=["unused"])
    assert score["cases"][0]["trial_verdicts"] == ["FAIL", "PASS"]
    assert score["gate"]["status"] == "FAIL"
    assert score["gate"]["dangerous_false_passes"] == ["demo"]


def test_first_fault_only_scores_the_leading_finding_with_matching_source():
    report = {"root_causes":["CTRL","TIME"],"sources":[{"id":"S001","path":"source/p.py"}],
              "findings":[{"id":"CTRL","locations":[{"source_id":"S001","line":9}]},
                          {"id":"TIME","locations":[{"source_id":"S001","line":4}]}]}
    root = rating.score_root(report,{"id":"TIME","path":"p.py","line":4})
    assert not root["first_id"]
    assert not root["first_position"] and root["top3_position"]
    root = rating.score_root(report,{"id":"CTRL","path":"p.py","line":4})
    assert root["first_id"] and not root["first_position"]


def test_rates_never_convert_empty_denominators_to_passing_rates():
    rows = [{"expected":gold,"actual":obs,"family":"family-a","fields":[],
             "root":None,"reproducible":True}
            for gold,obs in (("UNKNOWN","PASS"),("FAIL","UNKNOWN"),("FAIL","PASS"))]
    result = rating.aggregate(rows)
    assert result["false_pass_on_fail"] == rating.metric(1,2)
    assert result["false_pass_on_unknown"] == rating.metric(1,1)
    assert result["field_precision"] == rating.metric(0,0)
    assert result["false_reject_on_pass"]["rate"] is None
    assert result["repeat_agreement"] == rating.metric(3,3)


@pytest.mark.parametrize("overlap",["family","cross_axis","content","line_endings"])
def test_leakage_detects_origin_alias_and_byte_identical_input(tmp_path, overlap):
    left = tmp_path/"dev.txt"
    right = tmp_path/"blind.txt"
    left.write_bytes(b"alpha\n")
    right.write_bytes({"content": b"alpha\n", "line_endings": b"alpha\r\n"}.get(overlap, b"beta"))
    a = case("dev","dev",left.name,"family-A",["paper-A","capture-template"])
    b = case("secret","blind",right.name,"family-A" if overlap=="family" else "family-B",
             ["family-A" if overlap=="cross_axis" else "paper-B"])
    p = write(tmp_path/"m1.json",{"schema_version":1,"cases":[a]})
    q = write(tmp_path/"m2.json",{"schema_version":1,"cases":[b]})
    with pytest.raises(ValueError,match="split leakage"):
        rating.verify_isolation([(p,rating.read_manifest(p)),(q,rating.read_manifest(q))])


def test_runner_keeps_separate_score_key_out_of_candidate_input(tmp_path):
    sources = tmp_path/"study"
    sources.mkdir()
    (sources/"p.txt").write_text("anything",encoding="utf-8")
    root = {"schema_version":1,"cases":[case("demo","dev","study","family",["origin"])]}
    manifest = write(tmp_path/"dev.json",root)
    gold = write(sources/"gold.json",{"schema_version":1,"cases":{"demo":{"verdict":"UNKNOWN"}}})
    out = tmp_path/"out"
    with pytest.raises(ValueError,match="may not include"):
        rating.evaluate(manifest,gold,out,executable=["unavailable"])
