"""Deterministic JSON and offline HTML from the same verification results."""
from __future__ import annotations

import html
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
from typing import Any


def atomic_write(path: Path, text: str) -> None:
    """Keep a complete old report if writing its replacement fails."""
    with tempfile.NamedTemporaryFile(
        mode="w", encoding="utf-8", newline="\n", dir=path.parent,
        prefix=".lab-report-", delete=False,
    ) as handle:
        temp = Path(handle.name)
        try:
            handle.write(text)
            handle.close()
            os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)


def report_text(report: dict[str, Any]) -> str:
    return json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def terminal(report: dict[str, Any], explain: str | None = None) -> str:
    findings = report["findings"]
    by_id = {item["id"]: item for item in findings}
    selected = (
        [item for item in findings if item["id"] == explain] if explain else
        [by_id[id] for id in report["root_causes"][:3]]
    )
    header = f'{report["overall"]}  ·  {report["checked_scope"]}  ·  exit {report["exit_code"]}'
    lines = [header]
    if explain and not selected:
        lines.append(f"本次检查没有 {explain} 的结论")
    for item in selected:
        lines.append(f'{item["id"]} {item["status"]}  {item["message"]}')
        if item.get("formula_status"):
            lines.append(f'  原判据状态  {item["formula_status"]}')
        for location in item["locations"]:
            lines.append("  来源  " + format_location(report, location))
        for key, label in (("expected", "预期"), ("actual", "实际")):
            if item.get(key) is not None:
                lines.append(f"  {label}  {_render_value(item[key])}")
        if item.get("witness"):
            payload = json.dumps(item["witness"], ensure_ascii=False, sort_keys=True)
            lines.append("  反例  " + payload)
        if item.get("impact"):
            lines.append("  影响  " + ", ".join(item["impact"]))
        if item.get("fix"):
            lines.append(f'  下一步  {item["fix"]}')
    if explain is None:
        detailed = {item["id"] for item in selected}
        lines.extend(f'{item["id"]} {item["status"]}  {item["message"]}'
                     for item in findings if item["id"] not in detailed)
    return "\n".join(lines)


def report_html(report: dict[str, Any]) -> str:
    def esc(value):
        return html.escape(_render_value(value), quote=True)
    roots = set(report["root_causes"])
    sections = []
    for item in report["findings"]:
        badge = " · 主要诊断" if item["id"] in roots else ""
        witness = (
            json.dumps(item["witness"], ensure_ascii=False, sort_keys=True)
            if item.get("witness") else "—"
        )
        fields = [
            ("证据", item.get("evidence_kind")),
            ("来源", " → ".join(format_location(report, location) for location in item["locations"]) or "—"),
            ("预期", item.get("expected")),
            ("实际", item.get("actual")),
            ("反例", witness),
            ("影响", ", ".join(item.get("impact", ())) or "—"),
            ("下一步", item.get("fix")),
            ("复查", item.get("recheck", "—")),
        ]
        if item.get("formula_status"):
            fields.insert(0, ("原判据状态", item["formula_status"]))
        proof = item.get("proof_source")
        link = f'<p><a href="{_proof_name(proof)}">经 Lean 核验的源文件</a></p>' if proof else ""
        sections.append(
            f'<section id="{esc(item["id"])}"><h2>{esc(item["id"])} '
            f'<span>{esc(item["status"] + badge)}</span></h2>'
            f'<p>{esc(item["message"])}</p><dl>'
            + "".join(f"<dt>{esc(label)}</dt><dd>{esc(value)}</dd>" for label, value in fields)
            + "</dl>" + link + "</section>"
        )
    summary = ""
    if "acceptance" in report:
        accepted = report["acceptance"]
        status = "可签收" if accepted["eligible"] else "不可签收"
        reasons = "、".join(accepted["reasons"])
        summary = f'<p>验收 · {esc(status)} · {esc(accepted["scope"])} {esc(reasons)}</p>'
        if accepted["excluded"]:
            summary += f'<p>未纳入检查 · {esc(accepted["excluded"])}</p>'
    if report.get("runs"):
        instances = "".join(
            f'<li>{esc(run["experiment_id"])}.{esc(run["run_id"])} · {esc(run["overall"])}'
            + (f' · <a href="#{esc(run["first_mismatch"]["id"])}">首个失配</a>' if run["first_mismatch"] else "")
            + "</li>" for run in report["runs"]
        )
        summary += f"<ul>{instances}</ul>"
    return f"""<!doctype html>
<html lang="zh-Hans"><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>LabLean 核验报告</title>
<style>
:root{{font:16px/1.65 system-ui,sans-serif;color:#1e3436;background:#f4f8f6}}
main{{max-width:54rem;margin:auto;padding:1.5rem}}h1{{font-size:2rem;margin-bottom:.25rem}}
section{{background:white;border:1px solid #d7e7df;border-radius:.5rem;margin:1rem 0;padding:1rem}}
h2{{font:600 1.15rem ui-monospace,monospace}}span{{color:#127258}}
dl{{display:grid;grid-template-columns:auto 1fr;gap:.35rem 1rem}}dd{{margin:0;overflow-wrap:anywhere}}
</style>
<main><h1>LabLean 核验报告</h1>
<p>{esc(report["overall"])} · {esc(report["checked_scope"])} · 退出码 {esc(report["exit_code"])}</p>
<p>{esc(report.get("scope", "离线输入、受支持的时序和模型"))}</p>
<p>范围覆盖离线输入、受支持的时序和模型。真实测量状态见 EMP-001。</p>
{summary}
{"".join(sections)}</main></html>
"""


def _proof_name(source):
    return f"proof-{sha256(source.encode('utf-8')).hexdigest()[:16]}.lean"


def write_report(directory: Path, report: dict[str, Any]) -> None:
    if directory.is_symlink() or getattr(directory, "is_junction", lambda: False)():
        raise OSError("report directory must be a local directory")
    directory.mkdir(exist_ok=True)
    for finding in report["findings"]:
        if source := finding.get("proof_source"):
            atomic_write(directory / _proof_name(source), source)
    atomic_write(directory / "index.html", report_html(report))
    atomic_write(directory / "report.json", report_text(report))


def format_location(report: dict, location: dict) -> str:
    source = location.get("source_id", "证据")
    path = next((item["path"] for item in report["sources"] if item["id"] == source), source)
    if "line" in location:
        column = f':{location["column"]}' if "column" in location else ""
        return f'{path}:{location["line"]}{column}'
    if "page" in location:
        return f'{path} 第 {location["page"]} 页'
    if "span" in location:
        return f'{path} · {location["span"]}'
    return path


def _render_value(value: Any) -> str:
    if isinstance(value, (dict, list)):
        return json.dumps(value, ensure_ascii=False, sort_keys=True)
    return "—" if value is None else str(value)
