"""Replay the locally attested mathematics for one frozen paper."""

from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import re
import stat

from ..contract import MAX_JSON, decode_json, valid_digest
from ..ingest.files import MAX_DOCUMENT_BYTES, reject_redirection


KIND = "quensen03302-v1"
PAPER_SHA256 = "3ad333a3a16fb5d87ed0b8653e86d342c28241f3fecd02f6d1711e765546094d"
PAPER_NAME = "paper.pdf"
INSTALL_ROOT = Path(os.environ.get("LAB_QUENSEN_HOME", Path.home() / ".lab-lean" / "quensen-v1"))
TRUST_NAME = ".quensen-trust.json"
PROOF_ROOT = INSTALL_ROOT
INDEX = Path(__file__).with_name("resources") / "quensen-index.json"
PROOF_RELEASE = "round2"
LOCK_NAME = "verified.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_ARTIFACT = 128 * 1024 * 1024
MAX_LOCKED_ARTIFACTS = 4096
_COMPONENT = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]{0,100}")
_WINDOWS_DEVICE = re.compile(r"(?i:CON|PRN|AUX|NUL|COM[0-9]|LPT[0-9])")


@dataclass(frozen=True)
class Target:
    module: str
    declaration: str
    page: int
    description: str
    evidence: str = "MATH"
    supporting: tuple[str, ...] = ()


# A fixed table, never inferred from the case or from the contents of a lock.
MATH = {
    "E04-ALL": Target("Global", "Register.global4", 5, "任意 k 可生成密度矩阵，N/2≤k<N 的式（4）"),
    "SQUEEZE-DOMAIN": Target("Physical", "Physical.squeezed_not_fullySep", 4,
                             "N≥2 且分母严格正时，压缩比例小于一排除完全可分性"),
    "E22-E23-K1": Target("Global", "Register.global1", 11, "k=1、N>1，各根号输入非负时的式（22）与（23）"),
    "E22-E23-K2": Target("Global", "Register.global2", 11, "k=2、N>2，各根号输入非负时的式（22）与（23）"),
    "E22-N12-K10-DOMAIN": Target("DepthTenInterval", "Quensen.DepthTen.eq22_outside_domain", 11,
                                  "N=12、k=10、S=607/18 时根号输入为 −41/108，域诊断通过，式（22）不适用"),
    "E23-N12-K10-ORIGINAL": Target("DepthTenInterval", "Quensen.DepthTen.eq23_interval", 11,
                                    "N=12、k=10、S=607/18、V=27/406 时 V 高于式（23）的原函数阈值，未违反该不等式，不能排除 k=10",
                                    supporting=("Quensen.DepthTen.eq23_separation_margin",)),
    "E23-EVEN-NEAR-TOTAL": Target("ExactNearTotal", "Quensen.ExactNear.original23_even_near_total", 11,
                                  "偶数 k、N≥10 且 k<N≤k+2 时，所有 k 可生成态在 u23≥0 的定义域内都满足式（23），且 u23≤1"),
    "E23-N12-K10-ALL-DOMAIN": Target("ExactNearTotal", "Quensen.ExactNear.original23_twelve_ten", 11,
                                    "N=12 时，所有 10 可生成态在 u23≥0 的定义域内都满足式（23），且 u23≤1"),
    "E22-N12-K10-LOW-DOMAIN": Target("ExactNearTotal", "Quensen.ExactNear.original22_twelve_ten_low", 11,
                                    "N=12 时，所有 10 可生成态在 0≤u22≤2/15 内满足式（22）"),
    "F-ORIGINAL-POLYNOMIAL": Target("OriginalSpinReduction", "OriginalSpin.exact_polynomial_values", 11,
                                    "非负均值域中的单个不可约自旋原方差优化，与实振幅多项式可行值集精确等价"),
    "E24-DISCRETE": Target("ExtremeDiscrete", "Quensen.Extreme.discrete_partition_bound", 11, "任意合法块大小列表的 R 和至多为 X"),
    "E24-ATTAIN": Target("PhysicalAttain", "Physical.packed_physical_attains", 11, "物理块张量积达到 X，并达到纵向奇偶谱下界"),
    "E25-BOUND": Target("PhysicalDicke", "Physical.physical_rBound", 11, "任意单块密度态的横向二阶矩和至多为 R(n)"),
    "E25-ATTAIN": Target("PhysicalDicke", "Physical.dicke_attains_R", 11, "中心 Dicke 纯态达到单块的横向二阶矩上界"),
    "E26-REMAINDER": Target("ExtremeDiscrete", "Quensen.Extreme.euclidean_partition", 11, "k>0 的商余分解及无截断减法"),
    "E27-SECOND": Target("Global", "Register.global27", 11, "k 可生成且纵向二阶矩严格为零时的式（27）"),
    "E27-SUPPORT": Target("Support", "Register.supported27", 11, "k 可生成且支撑位于零磁化子空间时的式（27）"),
    "E27-ATTAIN": Target("PhysicalAttain", "Physical.eq27_attains", 11, "偶数 N 时可由实际零磁化块张量积达到式（27）的上界"),
    "E28-SEM": Target("Physical", "Physical.sep_bound28", 11, "固定 N≥1 的完全可分密度态满足式（28）"),
    "E29-MIX": Target("Physical", "Physical.sector_bound29", 11, "逐 N 可分态及共同扇区权重下的式（29）"),
    "WEAK-BOUND": Target("Support", "Register.global_conservative", 11,
                         "任意合法 k 的 Robertson 保守见证，分别应用两条判据的仿射输入"),
    "U-TO-M-MODEL": Target("PulseEndToEnd", "PulseEndToEnd.timelineToReadout", 8,
                           "七个场景的理想分段哈密顿量对数差测量的回拉公式，设备输入仍需证据"),
    "PULSE-E28-MODEL": Target("EndPoint", "EndPoint.pulse28", 11,
                             "N≥2 且同一可分态在两个相差 π/2 的赤道理想读出下满足式（28）"),
    "POINT12-CONDITIONAL": Target("EndPoint", "EndPoint.conditional12", 5,
                                  "假设 N=12、同态、四分之一转动对称、规定理想相位，且横向矩 607/36、纵向方差 27/406、宇称绝对值 25/29，推出压缩比 2673/101297 并排除 10 可生成性",
                                  "CONDITIONAL-MATH"),
}
POINT_RESULTS = {
    "E22-N12-K10-DOMAIN": {
        "formula": "22", "status": "NOT_APPLICABLE", "N": 12, "k": 10,
        "S": "607/18", "u": "-41/108", "reason": "NEGATIVE_RADICAND",
    },
    "E23-N12-K10-ORIGINAL": {
        "formula": "23", "status": "APPLICABLE", "witness_status": "NO_VIOLATION", "N": 12, "k": 10,
        "S": "607/18", "V": "27/406", "u": "31/648",
        "original_rhs_interval": ["3/125", "49/2000"],
        "variance_minus_original_rhs_lower": "17053/406000",
        "excludes_k_producibility": False,
        "scope": "FIXED_POINT_ORIGINAL_FUNCTION",
    },
}
OPEN_THEORY = {
    "E22-GENERAL": "式（22）在一般 k≥3 的全域结论仍待证明。",
    "E23-GENERAL": "式（23）在一般 k≥3 的结论仍待证明。偶数 k 且块上限接近 N 的定理不适用于 k=9。",
}
OPEN_EXPERIMENT = {
    "HARDWARE": "历史请求、编译载荷和对应有效期的设备标定未闭合。",
    "COUNTS": "作者的原始观测或可追溯的处理后计数及覆盖证书未闭合。",
    "MATCHED-STATE": "同一制备总体与跨测量场景的配对证据未闭合。",
}
SCOPES = {
    "verified-math": tuple(MATH),
    "theory": (*MATH, *OPEN_THEORY),
    "full": (*MATH, *OPEN_THEORY, *OPEN_EXPERIMENT),
}


def describe(spec):
    if (not isinstance(spec, dict) or set(spec) != {"scope"}
            or not isinstance(spec["scope"], str) or spec["scope"] not in SCOPES):
        raise ValueError("quensen03302-v1 的 spec 只能选择已定义的 scope")
    scope = spec["scope"]
    return {"kind": KIND, "scope": scope, "required": list(SCOPES[scope]), "paper_sha256": PAPER_SHA256}


def _regular(path):
    reject_redirection(path)
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"{path.name} 需要实际普通文件")


def _bounded_bytes(path, limit):
    _regular(path)
    with path.open("rb") as stream:
        content = stream.read(limit + 1)
    if len(content) > limit:
        raise ValueError(f"{path.name} 超出读取上限")
    return content


def _hash_file(path, limit):
    _regular(path)
    digest = sha256()
    size = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            size += len(chunk)
            if size > limit:
                raise ValueError(f"{path.name} 超出读取上限")
            digest.update(chunk)
    return digest.hexdigest()


def _inside(root, name):
    if not isinstance(name, str) or len(name) > 240:
        raise ValueError("验收锁中的文件名无效")
    parts = PurePosixPath(name).parts
    if (not parts or len(parts) > 12 or "/".join(parts) != name
            or any(not _COMPONENT.fullmatch(p) or p.endswith(".")
                   or _WINDOWS_DEVICE.fullmatch(p.split(".")[0]) for p in parts)):
        raise ValueError("验收锁内文件路径越界")
    path = root
    reject_redirection(path)
    for component in parts:
        path /= component
        reject_redirection(path)
    return path


def _lean_path(value):
    if not isinstance(value, str) or not value or value.startswith(("\\\\", "//")):
        raise ValueError("Lean 需要安装端指定的本地绝对路径")
    path = Path(value)
    if not path.is_absolute() or path.name not in {"lean", "lean.exe"} or ".." in path.parts:
        raise ValueError("Lean 需要安装端指定的本地绝对路径")
    return path


def load_pinned_lock(expected, lean):
    """Validate installed evidence without invoking Lean or loading project code."""
    if not INSTALL_ROOT.is_absolute() or str(INSTALL_ROOT).startswith(("\\\\", "//")):
        raise ValueError("验收配置需要独立的本地绝对路径")
    if not valid_digest(expected):
        raise ValueError("安装端验收锁摘要无效")
    bundle = _inside(PROOF_ROOT, PROOF_RELEASE)
    path = _inside(bundle, LOCK_NAME)
    content = _bounded_bytes(path, MAX_JSON)
    if sha256(content).hexdigest() != expected:
        raise ValueError("当前 verified.json 与安装端验收锁摘要不符")
    locked = decode_json(content, LOCK_NAME)
    fields = {"status", "lean_sha256", "paper_sha256", "sources", "objects", "axioms"}
    audit_fields = {"version", "modules", "declarations", "check_exit", "source_list", "axiom_report", "upstream"}
    if (not isinstance(locked, dict) or not fields <= locked.keys() or locked.keys() - fields - audit_fields
            or locked["status"] != "kernel_checked"
            or locked["paper_sha256"] != PAPER_SHA256 or not valid_digest(locked["lean_sha256"])):
        raise ValueError("验收锁版本、状态、论文 SHA-256 或 Lean 摘要无效")
    if type(locked.get("check_exit")) is not int or locked["check_exit"] != 0:
        raise ValueError("内核验收退出码必须为 0")
    if not isinstance(locked.get("version"), str) or not locked["version"].startswith("Lean (version 4.36.0,"):
        raise ValueError("验收锁中的工具链版本无效")
    if _hash_file(lean, MAX_ARTIFACT) != locked["lean_sha256"]:
        raise ValueError("当前 Lean 文件与验收工具链摘要不符")
    for field, suffix in (("sources", ".lean"), ("objects", ".olean")):
        files = locked[field]
        if not isinstance(files, dict) or not 1 <= len(files) <= MAX_LOCKED_ARTIFACTS:
            raise ValueError("验收锁中的文件映射为空或无效")
        folded = set()
        for name, digest in files.items():
            if not name.endswith(suffix) or not valid_digest(digest) or name.casefold() in folded:
                raise ValueError("验收锁中的文件扩展名、摘要或大小写重名无效")
            folded.add(name.casefold())
            if _hash_file(_inside(bundle, name), MAX_ARTIFACT) != digest:
                raise ValueError(f"当前 {name} 与核验记录不符")
    axioms = locked["axioms"]
    if not isinstance(axioms, dict) or not axioms:
        raise ValueError("验收锁缺少实际声明的公理审计")
    for target in MATH.values():
        if f"{target.module}.lean" not in locked["sources"] or f"{target.module}.olean" not in locked["objects"]:
            raise ValueError(f"验收锁缺少本轮源码或对象证据 {target.module}")
        for declaration in (target.declaration, *target.supporting):
            permitted = axioms.get(declaration)
            if (not isinstance(permitted, list)
                    or not all(isinstance(a, str) and a in ALLOWED_AXIOMS for a in permitted)
                    or len(set(permitted)) != len(permitted)):
                raise ValueError(f"验收锁缺少受信声明或有效公理 {declaration}")
    # A reviewer pin binds local objects. The distributed index independently binds
    # the entire source set and transitive axiom sets, including helper declarations.
    index = decode_json(_bounded_bytes(INDEX, MAX_JSON), INDEX.name)
    if (index["paper_sha256"] != PAPER_SHA256 or locked["sources"] != index["sources"]
            or set(locked["objects"]) != {f[:-5] + ".olean" for f in index["sources"]}
            or locked.get("upstream") != index["upstream"]
            or locked.get("modules") != len(index["sources"])
            or locked.get("declarations") != len(index["axioms"])):
        raise ValueError("验收锁与发行版的完整源码、依赖或声明数量不符")
    if (axioms.keys() != index["axioms"].keys()
            or any(not isinstance(group, list)
                   or not all(isinstance(a, str) and a in ALLOWED_AXIOMS for a in group)
                   or sorted(group) != sorted(index["axioms"][name]) for name, group in axioms.items())):
        raise ValueError("验收锁与发行版的完整公理审计不符")
    return locked


def install_pin(expected, lean):
    """Called by a local installer with an independently supplied digest."""
    import json

    lean = _lean_path(str(lean))
    load_pinned_lock(expected, lean)
    path = INSTALL_ROOT / TRUST_NAME
    with path.open("x", encoding="utf-8") as stream:
        json.dump({"lock_sha256": expected, "lean_exe": str(lean), "proof_release": PROOF_RELEASE}, stream, indent=2)
        stream.write("\n")
    return path


def _installed_lock():
    path = INSTALL_ROOT / TRUST_NAME
    try:
        pin = decode_json(_bounded_bytes(path, MAX_JSON), TRUST_NAME)
    except FileNotFoundError as exc:
        raise ValueError("安装端尚未固定独立验收锁 SHA-256") from exc
    if (not isinstance(pin, dict) or set(pin) != {"lock_sha256", "lean_exe", "proof_release"}
            or pin["proof_release"] != PROOF_RELEASE):
        raise ValueError("安装端的验收配置字段无效")
    lock = load_pinned_lock(pin["lock_sha256"], _lean_path(pin["lean_exe"]))
    return pin["lock_sha256"], lock


def _row(id, status, message, *, evidence="MATH", actual=None, page=None, blocked_by=()):
    return {"id": id, "status": status, "message": message, "evidence_kind": evidence,
            "actual": actual, "blocked_by": list(blocked_by),
            "locations": [{"source_id": "PAPER", "page": page}] if page is not None else []}


def evaluate(case_file, spec, *, paper_path=None):
    facts = describe(spec)
    required = facts["required"]
    paper = paper_path if paper_path is not None else case_file.parent / PAPER_NAME
    if paper.suffix.lower() != ".pdf":
        raise ValueError("论文角色必须引用冻结版本的 PDF")
    rows = []
    lock = None
    try:
        digest = _hash_file(paper, MAX_DOCUMENT_BYTES)
    except FileNotFoundError:
        rows.append(_row("QUENSEN-PAPER", "UNKNOWN", "缺少冻结的论文 PDF。", evidence="SOURCE"))
        rows.append(_row("QUENSEN-LOCK", "UNKNOWN", "缺少用于绑定本次核验的论文 PDF。", evidence="LEAN",
                         blocked_by=("QUENSEN-PAPER",)))
    else:
        if digest != PAPER_SHA256:
            raise ValueError("论文 PDF 与固定的 NP03302 版本 SHA-256 不符")
        rows.append(_row("QUENSEN-PAPER", "PASS", "论文 PDF 与固定版本一致。",
                         evidence="SOURCE", actual={"sha256": digest}))
        try:
            lock_digest, lock = _installed_lock()
        except (ValueError, OSError) as exc:
            rows.append(_row("QUENSEN-LOCK", "UNKNOWN", str(exc), evidence="LEAN"))
    if lock is not None:
        rows.append(_row("QUENSEN-LOCK", "PASS", "本地验收锁、工具链及所列文件的摘要一致。",
                         evidence="LEAN", actual={"lock_sha256": lock_digest, "lean_sha256": lock["lean_sha256"],
                                                  "proof_release": PROOF_RELEASE}))
    for id, target in MATH.items():
        if lock is None:
            row = _row(id, "UNKNOWN", "本轮固定声明尚未匹配验收证据。", page=target.page,
                       evidence=target.evidence, actual={"declaration": target.declaration},
                       blocked_by=("QUENSEN-LOCK",))
            if id in POINT_RESULTS:
                row["formula_status"] = "UNKNOWN"
        else:
            source, obj = f"{target.module}.lean", f"{target.module}.olean"
            proof = {"declaration": target.declaration, "source": source, "object": obj,
                     "source_sha256": lock["sources"][source], "object_sha256": lock["objects"][obj],
                     "axioms": lock["axioms"][target.declaration], "lock_sha256": lock_digest,
                     "paper_sha256": PAPER_SHA256, "lean_sha256": lock["lean_sha256"],
                     "proof_release": PROOF_RELEASE}
            if target.supporting:
                proof["supporting_declarations"] = {name: lock["axioms"][name] for name in target.supporting}
            if id in POINT_RESULTS:
                proof["original_formula"] = dict(POINT_RESULTS[id])
            row = _row(id, "PASS", target.description + "。已匹配本地内核验收记录。", page=target.page,
                       evidence=target.evidence, actual=proof)
            if id in POINT_RESULTS:
                row["formula_status"] = POINT_RESULTS[id]["status"]
        rows.append(row)
    rows += [dict(_row(id, "UNKNOWN", message, page=11), out_of_scope=id not in required)
             for id, message in OPEN_THEORY.items()]
    rows += [dict(_row(id, "UNKNOWN", message, evidence="EMPIRICAL"), out_of_scope=id not in required)
             for id, message in OPEN_EXPERIMENT.items()]
    required = ["QUENSEN-PAPER", "QUENSEN-LOCK", *required]
    blockers = [row["id"] for row in rows if row["id"] in required and row["status"] != "PASS"]
    overall = "UNKNOWN" if blockers else "PASS"
    return {"schema_version": 1, "profile": "science-v1", "kind": KIND, "technical": "OK",
            "overall": overall, "exit_code": 2 if blockers else 0,
            "checked_scope": "PARTIAL" if blockers else "FULL", "scope": facts["scope"],
            "sources": [{"id": "CASE", "path": case_file.name}, {"id": "PAPER", "path": paper.name}],
            "findings": rows, "required": required, "root_causes": blockers,
            "first_blocker": blockers[0] if blockers else None}
