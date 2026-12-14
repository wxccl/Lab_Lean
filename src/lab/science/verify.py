"""Classify science evidence and keep mathematics separate from observations."""
from pathlib import Path

from lab.check.report import atomic_write, write_report

from .proof import verify_proof


CASES = {
    "rabi": ("DRIVE-001","NUMERIC"),
    "ramsey": ("DRIVE-001","NUMERIC"),
    "spinmixing": ("SPIN-001","BOUND"),
    "control": ("CTRL-001","BOUND"),
    "virtual-calibration": ("CAL-001","NUMERIC"),
}


def _run_case(kind, spec, directory):
    if kind in {"rabi","ramsey"}:
        from .drive import evaluate_drive
        return evaluate_drive(kind,spec)
    if kind=="spinmixing":
        from .spin_exchange import evaluate_spin
        return evaluate_spin(spec,directory)
    if kind=="control":
        from .control import evaluate_control
        return evaluate_control(spec)
    from .calibration import evaluate_calibration
    return evaluate_calibration(spec)


def _finding(id, status, message, *, evidence_kind, actual=None, witness=None, span=None):
    return {"id":id,"status":status,"message":message,"evidence_kind":evidence_kind,
            "actual":actual,"witness":witness,
            "locations":[{"source_id":"CASE","span":span}] if span else []}


def evaluate_science(case_file: Path, project: dict, *, paper_path=None):
    if (not isinstance(project,dict) or set(project)-{"schema_version","profile","kind","spec","label"}
            or type(project.get("schema_version")) is not int or project["schema_version"] != 1
            or project.get("profile")!="science-v1"):
        raise ValueError("科学核验需要 science-v1 JSON 文件")
    kind = project.get("kind")
    if kind == "quensen03302-v1":
        from .quensen import evaluate

        if "label" in project and not isinstance(project["label"], str):
            raise ValueError("label 需为文本")
        return evaluate(case_file, project.get("spec"), paper_path=paper_path), None, None
    if kind == "gps-wigner":
        from .refinement import evaluate_gps
        return evaluate_gps(case_file,project.get("spec"))
    if not isinstance(kind,str) or kind not in CASES or not isinstance(project.get("spec"),dict):
        raise ValueError("科学案例类型或 spec 无效")
    if "label" in project and not isinstance(project["label"],str):
        raise ValueError("label 需为文本")
    result = _run_case(kind,project["spec"],case_file.parent)
    status = result["status"]
    if status not in {"PASS","FAIL","UNKNOWN","UNSUPPORTED","INVALID","ERROR"}:
        raise RuntimeError("Unsupported science result")
    if status == "INVALID":
        raise ValueError(result["message"])
    if status == "ERROR":
        raise RuntimeError(result["message"])
    details = result.get("actual",result.get("details"))
    finding_data = {"reason":result["reason"],"data":details}
    id, evidence_kind = CASES[kind]
    rows = [_finding(id,status,result["message"], evidence_kind=evidence_kind,
                     actual=finding_data,witness=result.get("witness"),span=result.get("location","/spec"))]
    needed = [id]
    overall = status if status in {"PASS","FAIL"} else "UNKNOWN"
    proof_text = None
    proof_file = None
    technical = "OK"
    payload = result.get("lean")
    if payload is not None:
        needed.append("LEAN-001")
        audit, proof_text = verify_proof(payload)
        evidence = dict(audit.metadata)
        if audit.status=="PASS":
            proof_file = "proof-" + evidence["obligation_sha256"][:16] + ".lean"
            evidence["proof_file"] = proof_file
        else:
            proof_text = None
        rows.append(_finding("LEAN-001",audit.status,audit.message,evidence_kind="LEAN",
                             actual=evidence,span="/spec"))
        if audit.status not in {"PASS","FAIL"}:
            if audit.status=="ERROR":
                technical = overall = "ERROR"
            elif overall=="PASS":
                overall = "UNKNOWN"
        elif audit.status=="FAIL":
            # Rejection indicates an inconsistent proof pipeline, not a physics refutation.
            technical = overall = "ERROR"
    elif kind in {"rabi","ramsey","spinmixing"}:
        needed.append("LEAN-001")
        rows.append(_finding("LEAN-001","NOT_RUN","当前输入没有可实例化的完整 Lean 义务",
                             evidence_kind="LEAN",span="/spec"))
        if overall=="PASS":
            overall="UNKNOWN"
    rows.append(_finding("EMP-001","NOT_RUN","这是指定模型或虚拟标定。真实实验数据未核验",
                         evidence_kind="EMPIRICAL"))
    report = {"schema_version":1,"profile":"science-v1","kind":kind,"technical":technical,
              "overall":overall,"exit_code":{"PASS":0,"FAIL":1,"UNKNOWN":2,"ERROR":3}[overall],
              "checked_scope":"FULL" if overall in {"PASS","FAIL"} else "PARTIAL",
              "scope":"科学模型和输入指定的数值、证书或虚拟标定范围",
              "sources":[{"id":"CASE","path":case_file.name}],"findings":rows,"required":needed,
              "root_causes":[row["id"] for row in rows if row["id"]!="EMP-001" and row["status"]!="PASS"]}
    return report, proof_file, proof_text


def science_writer(directory, report, proof_file, proof_text):
    write_report(directory,report)
    if proof_file is not None:
        atomic_write(directory/proof_file,proof_text)
