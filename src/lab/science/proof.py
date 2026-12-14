"""Construct auditable Lean instances from typed, internally checked facts."""
from importlib.resources import files

from lab.check.lean import Audit, audit_trusted


OBLIGATION = "LabLeanScienceGenerated.obligation"
DRIVE_TYPES = {
    "LabLean.Drive.PhaseAgreement": 6,
    "LabLean.Drive.RabiExposure": 8,
}
CERT_TYPE = "LabLean.Certificates.Valid"
RELATIVE_TYPE = "LabLean.Certificates.RelativeRow"
PARITY_TYPE = "LabLean.Parity.CountClaim"


def _ints(values, count):
    if (not isinstance(values, (list, tuple)) or len(values) != count
            or any(type(x) is not int or x.bit_length() > 512 for x in values)):
        raise ValueError("证明输入必须是有界的整数")
    return " ".join(f"({x})" for x in values)


def _instance(payload):
    template = payload.get("template")
    declaration = payload.get("declaration")
    negated = payload.get("negated", False)
    if type(negated) is not bool:
        raise ValueError("证明方向无效")
    if template == "Drive.lean" and declaration in DRIVE_TYPES:
        args = _ints(payload["arguments"], DRIVE_TYPES[declaration])
        proposition = f"{declaration} {args}"
        if negated:
            proposition = f"¬ ({proposition})"
        statement = f"theorem obligation : {proposition} := by decide"
    elif template == "Parity.lean" and declaration == PARITY_TYPE and not negated:
        args = _ints(payload["arguments"], 5)
        num,den = (f"({x} : Int)" for x in payload["arguments"][2:4])
        statement = (f"theorem obligation : {PARITY_TYPE} {args} ∧ "
                     f"(-{den} ≤ {num} ∧ {num} ≤ {den}) :=\n"
                     f"  ⟨by decide, LabLean.Parity.range {args} (by decide)⟩")
    elif template == "Certificates.lean" and declaration in {CERT_TYPE,RELATIVE_TYPE} and not negated:
        args = _ints(payload["arguments"], 4)
        relative = declaration == RELATIVE_TYPE
        rows = payload["rows"]
        if not isinstance(rows, (tuple, list)) or not 1 <= len(rows) <= 256:
            raise ValueError("证书包含过多有限格点")
        chunks = []
        for row in rows:
            _ints(row, 7 if relative else 3)
            opening,closing = ("⟨","⟩") if relative else ("(",")")
            chunks.append(opening + ", ".join(map(str,row)) + closing)
        formatted = ",\n  ".join(chunks)
        if relative:
            row_type = "LabLean.Certificates.RelativeRow"
            declaration = "LabLean.Certificates.check_relative_domain_sound"
            first, count, lower, upper = (f"({number})" for number in payload["arguments"])
            proposition = f"""∀ offset : Nat, offset < {count} →
    ∃ row ∈ rows, row.id = {first} + offset ∧
      ∀ finite ideal : Int, (row.finiteLo ≤ finite ∧ finite ≤ row.finiteHi) →
      (row.idealLo ≤ ideal ∧ ideal ≤ row.idealHi) →
      0 < ideal ∧ {lower} * ideal ≤ 1000000 * (ideal - 100 * finite) ∧
        1000000 * (ideal - 100 * finite) ≤ {upper} * ideal"""
            checked = "(by decide) (by decide)"
        else:
            row_type = "LabLean.Certificates.Row"
            declaration = "LabLean.Certificates.check_sound"
            proposition = f"{CERT_TYPE} {args} rows"
            checked = "(by decide)"
        statement = (f"def rows : List {row_type} := [\n  {formatted}\n]\n"
                     f"theorem obligation : {proposition} :=\n"
                     f"  {declaration} {args} rows {checked}")
    else:
        raise ValueError("未登记的证明模板和命题")
    base = files("lab.science").joinpath("resources", template).read_bytes()
    canonical = base.decode("utf-8-sig").replace("\r\n","\n")
    source = (canonical + "\nnamespace LabLeanScienceGenerated\n" + statement +
              f"\nend LabLeanScienceGenerated\n#print axioms {OBLIGATION}\n")
    return source, base, declaration, negated


def application_status(audit, required, established):
    """Report a checked implication separately from its local instantiation."""
    if audit.status != "PASS":
        return {"status": audit.status, "message": audit.message}
    missing = sorted(set(required) - set(established))
    return {"status": "CONDITIONAL" if missing else "PASS", "missing": missing,
            "declaration": audit.metadata["declaration"]}


def verify_proof(payload):
    try:
        source, template, predicate, negative = _instance(payload)
    except (ValueError,OSError,KeyError,UnicodeError) as exc:
        return Audit("ERROR",f"无法生成已登记的具体义务。{exc}",{}), None
    raw = audit_trusted(source,template,OBLIGATION)
    metadata = dict(raw.metadata,predicate=predicate,negated=negative)
    return Audit(raw.status,raw.message,metadata), source
