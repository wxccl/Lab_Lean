from pathlib import Path

import pytest

from lab.formalize import extract, generate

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
