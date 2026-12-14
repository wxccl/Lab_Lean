import json
from pathlib import Path

import pytest

from lab.formalize import bound_fields, extract, generate
from lab.ingest.files import Source

METHODS = (
    "Target angle / pi = 0.300 +/- 0.005\n"
    "Model: resonant square pulse with fixed axis\n"
    "Pi time: [99, 101] tick\n"
)
EDGES = "gate.go_high(10 * tick)\ngate.go_low(40 * tick)\n"

def text_file(directory: Path, name: str, text: str) -> Path:
    path = directory / name
    path.write_text(text, encoding="utf-8")
    return path

@pytest.mark.parametrize(("content", "reason", "line"), [
    ("# legacy input\nprint 'sample'\n" + EDGES, "LEGACY_PRINT_SYNTAX", 2),
    ("# large module\nimport math\n" + "sample = 1\n" * 400, "SEQUENCE_LIMIT", 2),
])
def test_unsupported_module_retains_source_location(tmp_path, capsys, content, reason, line):
    from lab.cli import main

    source = text_file(tmp_path, "request.py", content)
    project = tmp_path / "request.lab"
    assert main(["formalize", str(source), "--out", str(project)]) == 0
    capsys.readouterr()
    assert main(["check", str(project), "--json"]) == 2
    report = json.loads(capsys.readouterr().out)
    timing = next(item for item in report["findings"] if item["id"] == "TIME-001")
    assert report["overall"] == timing["status"] == "UNKNOWN"
    assert timing["actual"] == reason
    assert timing["locations"] == [{"source_id": "S001", "line": line}]


def test_incomplete_python_remains_invalid(tmp_path):
    from lab.ingest.files import IntakeError

    source = text_file(tmp_path, "broken.py", "gate.go_low(\n")
    with pytest.raises(IntakeError, match="invalid Python syntax"):
        generate(source, tmp_path / "out")


def test_paper_and_sequence_are_independent(tmp_path):
    study = tmp_path / "合成材料"
    study.mkdir()
    text_file(study, "methods.txt", METHODS)
    text_file(study, "gate.py", EDGES.replace("40", "41"))
    result = generate(study, tmp_path / "out")
    assert result["pulse"]["end"] - result["pulse"]["start"] == 31
    assert result["goal"]["nominal"] == "3/10"
    assert result["goal"]["tolerance"] == "1/200"
    assert result["calibration"]["lo"] == 99
    assert result["gaps"] == []
    assert extract(tmp_path / "out", result["sources"]) == {
        key: result[key] for key in ("pulse", "goal", "calibration", "gaps")
    }

def test_extra_effect_never_executes_and_makes_request_unknown(tmp_path):
    payload = EDGES + "open('effect.txt', 'w').write('ran')\n"
    study = text_file(tmp_path, "gate.py", payload)
    out = tmp_path / "out"
    result = generate(study, out)
    assert result["goal"] is None
    assert result["pulse"] is None
    assert any(issue["reason"] == "UNSUPPORTED_SEQUENCE" for issue in result["gaps"])
    assert sorted(p.name for p in tmp_path.iterdir()) == ["gate.py", "out"]

def test_competing_inputs_need_selection(tmp_path):
    root = tmp_path / "study"
    root.mkdir()
    text_file(root, "a.txt", METHODS)
    text_file(root, "b.txt", METHODS.replace("0.300", "0.400"))
    text_file(root, "gate.py", EDGES)
    unselected = generate(root, tmp_path / "a")
    assert unselected["goal"] is None and unselected["pulse"] is not None
    assert len(unselected["sources"]) == 3
    selected = generate(root, tmp_path / "b", entry="b.txt")
    assert selected["goal"]["nominal"] == "2/5"
    assert len(selected["sources"]) == 2
    assert json.loads((tmp_path / "b" / "selection.json").read_text()) == {
        "selected": ["b.txt", "gate.py"], "excluded": ["a.txt"]
    }

@pytest.mark.parametrize("boundary", ["\n", "Experiment 2\n", "# 实验二\n", "Unspecified context\n"])
@pytest.mark.parametrize("reverse", [False, True])
def test_cross_context_calibration_cannot_fill_missing_pi_time(tmp_path, boundary, reverse):
    goal = "\n".join(METHODS.splitlines()[:2]) + "\n"
    unrelated = "Pi time: [99, 101] tick\n"
    first, second = (unrelated, goal) if reverse else (goal, unrelated)
    study = tmp_path / "study"
    study.mkdir()
    text_file(study, "paper.txt", first + boundary + second)
    text_file(study, "gate.py", EDGES)
    result = generate(study, tmp_path / "out")
    assert result["goal"]["nominal"] == "3/10"
    assert result["calibration"] is None
    gap = next(item for item in result["gaps"] if item["id"] == "GAP-CAL")
    assert gap["reason"] == "CALIBRATION_OUTSIDE_BLOCK"
    assert "paper.txt:" in gap["message"]

def test_explicit_lines_cannot_combine_different_blocks():
    from lab.ingest.paper import read_bound_paper
    source = Source("paper.txt", (METHODS + "\n# 实验二\n" +
                    METHODS.replace("0.300", "0.500")).encode(), "paper")
    keys = ("goal_line", "model_line", "calibration_line")
    first = read_bound_paper(source, "S001", dict(zip(keys, (1, 2, 3))))
    second = read_bound_paper(source, "S001", dict(zip(keys, (6, 7, 8))))
    crossed = read_bound_paper(source, "S001", dict(zip(keys, (1, 2, 8))))
    assert first["goal"]["nominal"] == "3/10" and first["calibration"]["location"]["line"] == 3
    assert second["goal"]["nominal"] == "1/2" and second["calibration"]["location"]["line"] == 8
    assert crossed["calibration"] is None

def test_explicit_channel_binding_requires_the_complete_static_script():
    source = Source("paper.txt", METHODS.encode(), "paper")
    binding = {"goal_line": 1, "model_line": 2, "calibration_line": 3, "channel": "gate"}
    script = Source("gate.py", EDGES.encode(), "sequence")
    valid = bound_fields(source, script, binding)
    wrong = bound_fields(source, script, {**binding, "channel": "other"})
    duplicate = Source("gate.py", (EDGES + EDGES).encode(), "sequence")
    assert valid["pulse"]["channel"] == "gate"
    assert wrong["pulse"] is None and wrong["gaps"][-1]["reason"] == "CHANNEL_BINDING_MISMATCH"
    assert bound_fields(source, duplicate, binding)["gaps"][-1]["reason"] == "NO_SINGLE_PULSE"

def test_repeated_declarations_are_ambiguous_even_when_values_match(tmp_path):
    source = text_file(tmp_path, "paper.txt", METHODS + METHODS)
    result = generate(source, tmp_path / "out")
    assert result["goal"] is None and result["calibration"] is None

def test_source_mutation_rejected(tmp_path):
    source = text_file(tmp_path, "gate.py", EDGES)
    out = tmp_path / "out"
    result = generate(source, out)
    text_file(out / "source", "gate.py", EDGES.replace("40", "41"))
    with pytest.raises(ValueError, match="SHA-256"):
        extract(out, result["sources"])

def test_plain_tex_keeps_its_line_provenance(tmp_path):
    src = text_file(tmp_path, "paper.tex", r"""
Target angle / $\pi$ = 0.300 $\pm$ 0.005 \\
\textbf{Model: resonant square pulse with a fixed axis} \\
Pi time: [99, 101] tick \\
""")
    result = generate(src, tmp_path / "out")
    assert result["goal"]["location"]["line"] == 2
    assert result["calibration"]["location"]["line"] == 4
    assert result["pulse"] is None

def test_defined_tick_scale_and_exact_arithmetic(tmp_path):
    src = text_file(tmp_path, "gate.py", "tick = 1e-6\n"
                    "t = (3 * tick + 17 * tick) / 2\n"
                    "gate.go_high(t)\n"
                    "gate.go_low(t + 30 * tick)\n")
    result = generate(src, tmp_path / "out")
    assert (result["pulse"]["start"], result["pulse"]["end"]) == (10, 40)
    assert result["pulse"]["off_location"]["line"] == 4

@pytest.mark.parametrize("content", [
    "if enable:\n    gate.go_high(10 * tick)\n    gate.go_low(40 * tick)\n",
    "gate.go_high(10)\ngate.go_low(40)\n",
    "gate.go_high(10 * tick)\nother.go_low(40 * tick)\n",
    "gate.go_high(10.5 * tick)\ngate.go_low(40 * tick)\n",
])
def test_scope_rejections_remain_unknown(tmp_path, content):
    result = generate(text_file(tmp_path, "gate.py", content), tmp_path / "out")
    assert result["pulse"] is None
    assert result["gaps"][-1]["id"] == "GAP-SEQ"
