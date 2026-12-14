"""Run only the installed Lean template, with a fixed declaration and integer inputs."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from importlib.resources import files
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PINNED_VERSION = "4.36.0"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
OBLIGATION = "LabLeanGenerated.obligation"
TIMEOUT = 30


@dataclass(frozen=True)
class Audit:
    status: str
    message: str
    metadata: dict
    source: str | None = None


def _run(binary: str, args: list[str], cwd: Path, env: dict) -> subprocess.CompletedProcess:
    return subprocess.run(
        [binary, *args], cwd=cwd, env=env, stdin=subprocess.DEVNULL,
        capture_output=True, encoding="utf-8", errors="replace", timeout=TIMEOUT,
        check=False,
    )


def _application(w: int, lo: int, hi: int, p: int | None) -> str:
    if any(type(n) is not int or abs(n) > 10**12 for n in (w, lo, hi)):
        raise ValueError("Lean input is outside the pinned profile")
    if p is not None and (type(p) is not int or abs(p) > 10**12):
        raise ValueError("Lean witness is outside the pinned profile")
    args = f"({w} : Int) ({lo} : Int) ({hi} : Int)"
    if p is None:
        proof = f"""
namespace LabLeanGenerated
theorem obligation : LabLean.Angle.Valid {args} :=
  LabLean.Angle.check_sound {args} (by decide)
end LabLeanGenerated
"""
    else:
        proof = f"""
namespace LabLeanGenerated
theorem obligation : ¬ LabLean.Angle.Valid {args} :=
  LabLean.Angle.reject {args} ({p} : Int) (by decide) (by decide) (by decide)
end LabLeanGenerated
"""
    return proof + f"\n#print axioms {OBLIGATION}\n"


def _rational_application(w: int, lo: int, hi: int, p: int | None,
                          bounds: tuple[int, int, int, int]) -> str:
    a, b, c, d = bounds
    if any(type(n) is not int or abs(n) > 10**40 for n in bounds):
        raise ValueError("Lean rational bound exceeds the supported range")
    if b <= 0 or d <= 0 or a * d > c * b:
        raise ValueError("Lean rational interval is invalid")
    if any(type(n) is not int or abs(n) > 10**12 for n in (w, lo, hi)):
        raise ValueError("Lean input is outside the pinned profile")
    if p is not None and (type(p) is not int or abs(p) > 10**12):
        raise ValueError("Lean witness is outside the pinned profile")
    args = " ".join(f"({n} : Int)" for n in (a, b, c, d, w, lo, hi))
    proposition = f"LabLean.Angle.RationalValid {args}"
    if p is None:
        derivation = f"LabLean.Angle.rational_sound {args} (by decide)"
    else:
        proposition = f"¬ {proposition}"
        derivation = (f"LabLean.Angle.rational_reject {args} ({p} : Int) "
                      "(by decide) (by decide) (by decide)")
    return f"""
namespace LabLeanGenerated
theorem obligation : {proposition} :=
  {derivation}
end LabLeanGenerated

#print axioms {OBLIGATION}
"""


def _lean_binary(override: str | None) -> Path | None:
    filename = override or shutil.which("lean")
    if filename is None:
        return None
    candidate = Path(filename)
    if not candidate.is_file():
        return None
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    # Resolve the pinned binary without running an elan launcher, which can
    # install a missing toolchain as a side effect.
    elan_executable = candidate.with_name("elan.exe" if os.name == "nt" else "elan")
    if candidate.parent.resolve() == (elan_home / "bin").resolve() or (
        elan_executable.is_file() and candidate.samefile(elan_executable)
    ):
        candidate = elan_home / "toolchains" / f"leanprover--lean4---v{PINNED_VERSION}" / "bin" / candidate.name
    return candidate.resolve() if candidate.is_file() else None


def _proof_material(w: int, lo: int, hi: int, p: int | None, model: str | None,
                    bounds: tuple[int, int, int, int] | None = None) -> tuple[str, bytes]:
    application = (_application(w, lo, hi, p) if bounds is None else
                   _rational_application(w, lo, hi, p, bounds))
    template = files("lab.check").joinpath("resources", "Angle.lean").read_bytes()
    source = template.decode("utf-8-sig") + "\n"
    if model is not None:
        source += model.removeprefix("import Std\n") + "\n"
        bridge_type = "LabLeanProject.RequestedAngleWithinBudget"
        if p is not None:
            bridge_type = "¬ " + bridge_type
        application += f"\nexample : {bridge_type} := {OBLIGATION}\n"
    return source + application, template


def proof_source(w: int, lo: int, hi: int, p: int | None = None, *,
                 model: str | None = None, bounds: tuple[int, int, int, int] | None = None) -> str:
    """Render exact Lean input for [a/b, c/d], or the legacy bound if omitted."""
    return _proof_material(w, lo, hi, p, model, bounds)[0]


def prove(w: int, lo: int, hi: int, p: int | None, *,
          model: str | None = None, bounds: tuple[int, int, int, int] | None = None) -> Audit:
    try:
        source, template = _proof_material(w, lo, hi, p, model, bounds)
    except ValueError:
        return Audit("UNSUPPORTED", "数值超出此 Lean 模板的受支持域", {})
    except OSError:
        return Audit("ERROR", "Lean 模板无法读取", {})
    audit = audit_trusted(source, template)
    if audit.status != "PASS":
        return audit
    metadata = dict(audit.metadata,statement="refutes_valid" if p is not None else "proves_valid")
    if model is not None:
        metadata["rendered_model_proposition"] = "LabLeanProject.RequestedAngleWithinBudget"
    message = ("Lean 内核已核验域内反例，反驳模型目标" if p is not None else
               "Lean 内核已证明给定模型和整数标定域内的目标")
    return Audit("PASS", message, metadata, source)


def audit_trusted(source: str, template: bytes, declaration: str = OBLIGATION) -> Audit:
    """Run internally rendered Lean only. The caller must own the renderer."""
    override = os.environ.get("LAB_LEAN_BIN")
    if override and not Path(override).is_absolute():
        return Audit("NOT_RUN", "LAB_LEAN_BIN 需要绝对路径", {})
    try:
        binary = _lean_binary(override)
    except OSError:
        return Audit("NOT_RUN", "无法读取 Lean 工具链路径", {})
    if binary is None:
        return Audit("NOT_RUN", f"找不到 Lean {PINNED_VERSION} 可执行文件", {})
    env = {
        key: os.environ[key]
        for key in ("PATH", "SystemRoot", "SYSTEMROOT", "WINDIR", "HOME", "USERPROFILE",
                    "LOCALAPPDATA", "TMPDIR", "TEMP", "TMP")
        if key in os.environ
    }
    try:
        with tempfile.TemporaryDirectory(prefix="lablean-proof-") as tmp:
            cwd = Path(tmp)
            result = _run(str(binary), ["--version"], cwd, env)
            version_match = re.match(r"Lean \(version ([0-9.]+)(?=[,\s)])", result.stdout)
            detected = version_match.group(1) if version_match else None
            if result.returncode or detected != PINNED_VERSION:
                return Audit("NOT_RUN", f"核验需要 Lean {PINNED_VERSION}，检测到 {detected or '未知版本'}", {})
            (cwd / "Obligation.lean").write_text(source, encoding="utf-8", newline="\n")
            result = _run(str(binary), ["Obligation.lean"], cwd, env)
    except subprocess.TimeoutExpired:
        return Audit("UNKNOWN", "Lean 超时，证明状态未建立", {})
    except (OSError, UnicodeError):
        return Audit("ERROR", "Lean 核验环境无法启动或模板无法读取", {})
    audit = {
        "lean_version": PINNED_VERSION,
        "declaration": declaration,
        "template_sha256": sha256(template).hexdigest(),
        "obligation_sha256": sha256(source.encode("utf-8")).hexdigest(),
    }
    if result.returncode:
        audit["returncode"] = result.returncode
        audit["diagnostic"] = (result.stdout + result.stderr)[-1500:]
        if result.returncode < 0 or result.returncode >= 128:
            return Audit("ERROR", "Lean 进程异常退出", audit)
        audit["physical_status"] = "UNKNOWN"
        return Audit("FAIL", "Lean 未接受此核验义务", audit)
    prefix = rf"(?m)^'{re.escape(declaration)}' "
    printed = re.search(prefix + r"depends on axioms:\s*\[([^\]]*)\]\s*$", result.stdout)
    no_axioms = re.search(prefix + r"does not depend on any axioms\s*$", result.stdout)
    axioms = sorted(x.strip() for x in printed[1].split(",") if x.strip()) if printed else []
    if not printed and not no_axioms:
        return Audit("ERROR", "Lean 公理审计结果缺失", audit)
    audit["axioms"] = axioms
    if set(axioms) - ALLOWED_AXIOMS:
        audit["physical_status"] = "UNKNOWN"
        return Audit("FAIL", "声明依赖未批准公理", audit)
    return Audit("PASS", "Lean 内核已接受具体核验义务", audit)
