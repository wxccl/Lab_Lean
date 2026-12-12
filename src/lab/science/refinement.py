"""Compare frozen GPS intent, independent request reconstruction, and conditional readout."""
from fractions import Fraction
from hashlib import sha256
from pathlib import PurePosixPath

from lab.contract import MAX_JSON, read_json

from .proof import verify_proof


SOURCES = ("target", "trace", "calibration", "readout")
ORDER = ("SM", "MW1", "MW2", "MW3", "MW4", "CLEAR", "READ")
MODES = {
    "SM": ["P","S","H"], "MW1": ["S","A"], "MW2": ["A","H"],
    "MW3": ["P","A"], "MW4": ["A","S"], "CLEAR": ["A","B+","B-"],
    "READ": ["P","S"],
}
MEASUREMENT = "finite-spin-rotated-parity"


def _safe_file(root, relative):
    if (not isinstance(relative,str) or not relative or "\\" in relative or ":" in relative
            or any(ord(char)<32 for char in relative)):
        raise ValueError("证据路径需为项目内的 JSON 相对路径")
    path = PurePosixPath(relative)
    if path.is_absolute() or ".." in path.parts or path.suffix != ".json":
        raise ValueError("证据路径越界或后缀无效")
    result = root
    for part in path.parts:
        result /= part
        if result.is_symlink() or getattr(result,"is_junction",lambda:False)():
            raise ValueError("证据路径不能跟随链接")
    return result


def _digest(path):
    with path.open("rb") as stream:
        data = stream.read(MAX_JSON+1)
    if len(data)>MAX_JSON:
        raise ValueError("GPS 证据超过 JSON 上限")
    return sha256(data).hexdigest()


def _load(path):
    digest = _digest(path)
    data = read_json(path)
    if _digest(path)!=digest:
        raise ValueError("读取期间证据发生变化")
    if not isinstance(data,dict) or type(data.get("schema_version")) is not int or data["schema_version"]!=1:
        raise ValueError("GPS 证据需要 schema_version=1 的对象")
    return data,digest


def _q(value, field):
    if type(value) not in (int,str) or len(str(value))>100:
        raise ValueError(f"{field} 需要有界有理数")
    try:
        result = Fraction(value)
    except (ValueError,ZeroDivisionError) as exc:
        raise ValueError(f"{field} 不是有理数") from exc
    if max(result.numerator.bit_length(),result.denominator.bit_length())>256:
        raise ValueError(f"{field} 超过精确运算范围")
    return result


def _pos(value, label, upper=10**12):
    if type(value) is not int or not 0<=value<=upper:
        raise ValueError(f"{label} 需要有界非负整数")
    return value


def _row(id,status,reason,message,*,data=None,witness=None,locations=None,kind="SOURCE"):
    return {"id":id,"status":status,"message":message,"actual":{"reason":reason,"data":data},
            "witness":witness,"locations":locations or [],"evidence_kind":kind}


def _loc(label,span):
    return {"source_id":label,"span":span}


def _result(rows,sources,proof=None):
    statuses = {row["status"] for row in rows}
    overall = ("ERROR" if "ERROR" in statuses else "FAIL" if "FAIL" in statuses else
               "UNKNOWN" if statuses & {"UNKNOWN","UNSUPPORTED","NOT_RUN"} else "PASS")
    required = [row["id"] for row in rows]
    first = next((row for row in rows if row["status"]=="FAIL"),None)
    blocked = next((row for row in rows if row["status"] in {"ERROR","UNKNOWN","NOT_RUN","UNSUPPORTED"}),None)
    report = {
        "schema_version":1,"profile":"science-v1","kind":"gps-wigner",
        "technical":"ERROR" if overall=="ERROR" else "OK","overall":overall,
        "exit_code":{"PASS":0,"FAIL":1,"UNKNOWN":2,"ERROR":3}[overall],
        "checked_scope":"FULL" if overall=="PASS" else "PARTIAL",
        "scope":"独立 GPS 请求轨迹、有限原子模型和条件旋转宇称",
        "sources":sources,"required":required,"findings":rows+[
            _row("EMP-001","NOT_RUN","EMPIRICAL_NOT_RUN","未核验设备实际装载或实验测量",kind="EMPIRICAL")],
        "root_causes":[row["id"] for row in rows if row["status"]!="PASS"],
        "first_mismatch":{"id":first["id"],"reason":first["actual"]["reason"],
                          "locations":first["locations"],"witness":first["witness"]} if first else None,
        "first_blocker":{"id":blocked["id"],"reason":blocked["actual"]["reason"],
                         "locations":blocked["locations"]} if blocked else None,
    }
    return report,*(proof or (None,None))


def _operation_list(target):
    if set(target)!={"schema_version","tick_ns","total_atoms","manifold","operations","readout"}:
        raise ValueError("GPS 理论目标字段无效")
    operations = target["operations"]
    if not isinstance(operations,list) or len(operations) not in (6,7):
        raise ValueError("GPS 理论目标需要 SM、MW1–4、CLEAR 和可选 READ")
    if _pos(target["tick_ns"],"tick_ns")==0:
        raise ValueError("tick_ns 必须为正")
    _pos(target["total_atoms"],"total_atoms")
    if target["manifold"]!="F1":
        raise ValueError("理论目标需使用 F1 流形")
    last_end = 0
    for id,op in zip(ORDER,operations):
        expected = {"id","modes","start_tick","end_tick"}
        if id != "CLEAR":
            expected |= {"phase_turns","exchange_action_rad" if id=="SM" else "angle_turns"}
        if (not isinstance(op,dict) or set(op)!=expected or op["id"]!=id
                or op["modes"]!=MODES[id]):
            raise ValueError(f"理论目标 {id} 的字段或跃迁与四脉冲约定不符")
        start = _pos(op["start_tick"],id)
        end = _pos(op["end_tick"],id)
        if end<=start or start<last_end:
            raise ValueError(f"理论目标 {id} 的时窗非法或重叠")
        last_end = end
        for name in expected-{"id","modes","start_tick","end_tick"}:
            _q(op[name],name)
    return operations


def _exact_diff(target, trace, planned):
    for field in ("tick_ns","total_atoms","manifold"):
        compare_name = "prepared_total" if field=="total_atoms" else field
        if target[field]!=trace.get(compare_name):
            return {"field":field,"expected":target[field],"actual":trace.get(compare_name),
                    "target_path":"/"+field,"payload_path":"/"+compare_name}
    rebuilt = trace["operations"]
    for index in range(max(len(planned),len(rebuilt))):
        a = planned[index] if index<len(planned) else None
        b = rebuilt[index] if index<len(rebuilt) else None
        if a is None or b is None:
            return {"operation":(a or b)["id"],"field":"operation_count",
                    "expected":a,"actual":b,"target_path":f"/operations/{index}",
                    "payload_path":f"/operations/{index}"}
        for name in ("id","modes","start_tick","end_tick","exchange_action_rad","angle_turns","phase_turns"):
            if name not in a:
                continue
            av,bv = a[name],b.get(name)
            if name in ("angle_turns","exchange_action_rad","phase_turns") and bv is not None:
                mod = 1 if name=="phase_turns" else None
                aq,bq = _q(av,name),_q(bv,name)
                equal = (aq-bq)%mod==0 if mod else aq==bq
            else:
                equal = av==bv
            if not equal:
                source = b.get("source",{})
                raw_field = {"start_tick":"start","end_tick":"end","phase_turns":"phase",
                             "angle_turns":"amplitude","exchange_action_rad":"amplitude",
                             "modes":"mapping","id":"mapping"}[name]
                role = "calibration" if raw_field=="mapping" else "trace"
                witness = {"operation":a["id"],"field":name,"expected":av,"actual":bv,
                           "target_path":f"/operations/{index}/{name}",
                           "payload_path":source.get(raw_field) or source.get("start") or "/events",
                           "payload_role":role,"reconstructed_path":f"/operations/{index}/{name}",
                           "payload_evidence":source,"tick":b.get("start_tick")}
                if name in {"start_tick","end_tick"} and type(bv) is int:
                    witness["delta_tick"] = bv-av
                return witness
    return None


def _simulation(ops, atoms, route):
    from .gps import simulate_gps

    prep = {"total_atoms":atoms,"manifold":"F1","coupling_phase_turns":ops[0]["phase_turns"],
            "exchange_action_rad":ops[0]["exchange_action_rad"]}
    if len(ops)==7:
        readout = {k:ops[-1][k] for k in ("angle_turns","phase_turns")}
    else:
        readout = None
    pulses = [{k:p[k] for k in ("id","angle_turns","phase_turns")} for p in ops[1:5]]
    return simulate_gps(prep,pulses,readout,route=route)


def _group(joint):
    return {(row["H"],row["S"]):row["p"] for row in joint}


def _readout_target(target):
    expected = {"kernel","herald_mode","signal_mode","herald_count","min_herald_mass",
                "parity_tolerance","herald_fraction_tolerance","numeric_tolerance"}
    desc = target["readout"]
    if not isinstance(desc,dict) or not expected<=desc.keys() or set(desc)-expected-{"joint_tolerance"}:
        raise ValueError("理论条件观测字段无效")
    _pos(desc["herald_count"],"herald_count",10**9)
    for name in desc.keys()-{"kernel","herald_mode","signal_mode","herald_count"}:
        q = _q(desc[name],name)
        if not 0<q<=1:
            raise ValueError(f"目标 {name} 需落在 (0,1]")
    return desc


def _observation_row(desc, theory, rebuilt, result, counts):
    from .measurement import conditional_parity
    k = desc["herald_count"]
    tm,tp = conditional_parity(theory["joint"],k)
    rm,rp = conditional_parity(rebuilt["joint"],k)
    observation = result["actual"]
    evidence = {"theory_mass":tm,"theory_parity":tp,"reconstructed_mass":rm,
                "reconstructed_parity":rp,"counts":observation}
    at = [_loc("readout","/joint_counts"),_loc("target","/readout")]
    minimum = float(_q(desc["min_herald_mass"],"min_herald_mass"))
    if tp is None or rp is None or min(tm,rm)<minimum:
        return _row("GPS-OBS","UNKNOWN","SMALL_DENOMINATOR","预测的 herald 概率缺少所需下界",
                    data=evidence,locations=at,kind="NUMERIC")
    # Convert display values to exact rationals for comparing stated intervals.
    # The converted centers are still floating predictions. This is conditional
    # scale accounting and is not a rigorous error bound on Fock propagation.
    parity_limit = _q(desc["parity_tolerance"],"parity_tolerance")
    fraction_limit = _q(desc["herald_fraction_tolerance"],"herald_fraction_tolerance")
    bounds = observation["parity_interval"]
    if observation.get("statistics"):
        return _row("GPS-OBS","UNKNOWN","STATISTICAL_COMPARISON_NOT_BOUND",
                    "本检查只比较固定合成计数。统计区间需另行定义理论接受规则",
                    data=evidence,locations=at,kind="NUMERIC")
    lo,hi = (_q(v,"parity_interval") for v in bounds)
    mass = _q(observation["herald_fraction"],"herald_fraction")
    float_margin = _q(desc["numeric_tolerance"],"numeric_tolerance")
    # Conditional amplification if a joint TV bound epsilon were available.
    # For |g|<=1: |E_P[g|H]-E_Q[g|H]| <= 3 epsilon / min(P(H),Q(H)).
    # Indeed the g-weighted numerator differs by <= 2 epsilon and
    # the denominator by <= epsilon. Here TV is a numerical diagnostic.
    for label,pred_mass,pred_parity in (("theory",tm,tp),("reconstructed",rm,rp)):
        center = Fraction(str(pred_parity))
        evidence[label+"_accepted_parity"] = [str(center-parity_limit),str(center+parity_limit)]
        if abs(mass-Fraction(str(pred_mass)))>fraction_limit+float_margin:
            return _row("GPS-OBS","FAIL","HERALD_FRACTION_OUTSIDE_TOLERANCE",
                        "计数 herald 比例与冻结模型对照超限",data=evidence,
                        witness={"route":label,"measured_fraction":str(mass),"expected":pred_mass},
                        locations=at,kind="NUMERIC")
        if abs(mass-Fraction(str(pred_mass)))>fraction_limit-float_margin:
            return _row("GPS-OBS","UNKNOWN","HERALD_FRACTION_NEAR_TOLERANCE",
                        "herald 比例差异接近预设容差",data=evidence,locations=at,kind="NUMERIC")
        if hi < center-parity_limit-float_margin or lo > center+parity_limit+float_margin:
            return _row("GPS-OBS","FAIL","PARITY_OUTSIDE_TOLERANCE",
                        "条件宇称区间与预测容差不相交",data=evidence,
                        witness={"route":label,"observed":bounds,"expected":evidence[label+"_accepted_parity"]},
                        locations=at,kind="NUMERIC")
        if lo < center-parity_limit+float_margin or hi > center+parity_limit-float_margin:
            return _row("GPS-OBS","UNKNOWN","PARITY_INTERVAL_STRADDLES",
                        "分类误差区间不足以确认条件宇称满足容差",data=evidence,locations=at,kind="NUMERIC")
    if "joint_tolerance" in desc:
        if _q(observation["classification_allowance"],"classification_allowance") != 0:
            return _row("GPS-OBS","UNKNOWN","JOINT_CLASSIFICATION_UNBOUND",
                        "仅有条件组内分类界，无法核验完整联合直方图",data=evidence,
                        locations=at,kind="NUMERIC")
        observed = {(r["H"],r["S"]):Fraction(r["count"],observation["total_count"])
                    for r in counts}
        tolerance = _q(desc["joint_tolerance"],"joint_tolerance")
        evidence["joint_tv_to_counts"] = {}
        for label,joint in (("theory",theory["joint"]),("reconstructed",rebuilt["joint"])):
            predicted = {k:Fraction(str(p)) for k,p in _group(joint).items()}
            bins = observed.keys()|predicted.keys()
            deltas = {pair:abs(observed.get(pair,0)-predicted.get(pair,0)) for pair in bins}
            distance = sum(deltas.values())/2
            evidence["joint_tv_to_counts"][label] = float(distance)
            if distance>tolerance+float_margin:
                pair = max(sorted(deltas),key=deltas.get)
                return _row("GPS-OBS","FAIL","JOINT_HISTOGRAM_OUTSIDE_TOLERANCE",
                            "合成联合直方图与预测分布超出容差",data=evidence,
                            witness={"route":label,"H":pair[0],"S":pair[1],
                                     "observed":str(observed.get(pair,0)),
                                     "predicted":str(predicted.get(pair,0))},
                            locations=at,kind="NUMERIC")
            if distance>tolerance-float_margin:
                return _row("GPS-OBS","UNKNOWN","JOINT_HISTOGRAM_NEAR_TOLERANCE",
                            "联合直方图差异接近预设容差",data=evidence,locations=at,kind="NUMERIC")
    return _row("GPS-OBS","PASS","SYNTHETIC_OBSERVABLES_AGREE",
                "冻结模型、重建轨迹和合成计数的条件宇称与 herald 比例一致",
                data=evidence,locations=at,kind="NUMERIC")


def _audit_row(payload):
    if not payload:
        return None,None
    audit,text = verify_proof(payload)
    proof = None
    metadata = dict(audit.metadata)
    status = audit.status
    if audit.status=="PASS":
        file = "proof-"+metadata["obligation_sha256"][:16]+".lean"
        metadata["proof_file"] = file
        proof = file,text
    elif audit.status=="FAIL":
        status = "ERROR"
    finding = _row("LEAN-001",status,"KERNEL_AUDIT",audit.message,
                   locations=[_loc("readout","/joint_counts")],kind="LEAN")
    finding["actual"].update(metadata)
    return finding,proof


def _phase_counterproof(diff):
    from math import lcm
    if diff["field"]!="phase_turns" or diff["actual"] is None:
        return None
    actual = _q(diff["actual"],"actual")
    expected = _q(diff["expected"],"expected")
    scale = lcm(actual.denominator,expected.denominator)
    payload = {"template":"Drive.lean","declaration":"LabLean.Drive.PhaseAgreement",
               "arguments":[scale,0,0,int(actual*scale),0,int(expected*scale)],"negated":True}
    row,proof = _audit_row(payload)
    row["locations"] = [_loc("target",diff["target_path"]),_loc("trace",diff["payload_path"])]
    return row,proof


def evaluate_gps(case_file, spec):
    if not isinstance(spec,dict) or set(spec)-{"mode","lock",*SOURCES} or spec.get("mode") not in {"synthetic","field"}:
        raise ValueError("GPS 案例需要 synthetic 或 field 模式")
    from .gps import UnsupportedGPS
    from .gps_trace import reconstruct_trace
    from .measurement import evaluate_measurement

    sources = [{"id":"CASE","path":case_file.name}]
    for key in (*SOURCES,"lock"):
        if key in spec:
            _safe_file(case_file.parent,spec[key])
            sources.append({"id":key,"path":spec[key]})
    rows = []
    if spec["mode"]=="field":
        return _result([_row("GPS-SOURCE","UNKNOWN","FIELD_EVIDENCE_NOT_PAIRED",
            "需配对本次 GPS 编译 shot、参数、标定有效窗、波形装载与条件读出",
            data={"required":["GPS source / expanded globals / connection table / version",
                              "shot HDF5", "AWG phase table / loading record", "paired joint counts"]},
            locations=[_loc("CASE","/spec/mode")])],sources)
    files = {}
    missing = []
    for role in (*SOURCES,"lock"):
        if role not in spec:
            missing.append(role)
            continue
        path = _safe_file(case_file.parent,spec[role])
        if not path.is_file():
            missing.append(role)
        else:
            files[role] = path
    if len({p.resolve() for p in files.values()})!=len(files):
        raise ValueError("各证据角色不能指到同一个文件")
    if "lock" in missing or "target" in missing:
        return _result([_row("GPS-SOURCE","UNKNOWN","EVIDENCE_MISSING","缺少理论目标或证据锁",
                             data={"missing":missing},locations=[_loc("CASE","/spec")])],sources)
    lock,_ = _load(files["lock"])
    if set(lock)!={"schema_version","sha256"} or not isinstance(lock["sha256"],dict) or set(lock["sha256"])!=set(SOURCES):
        raise ValueError("证据锁需要四种证据的 SHA-256")
    if any(not isinstance(v,str) or len(v)!=64 or any(c not in "0123456789abcdef" for c in v)
           for v in lock["sha256"].values()):
        raise ValueError("证据锁 SHA-256 格式无效")
    material = {}
    for role in SOURCES:
        if role in files:
            datum,digest = _load(files[role])
            if digest!=lock["sha256"][role]:
                return _result([_row("GPS-SOURCE","UNKNOWN","EVIDENCE_STALE",
                    "材料摘要与证据锁不一致，不能沿用旧结论",data={"role":role},
                    locations=[_loc(role,"/"),_loc("lock",f"/sha256/{role}")])],sources)
            material[role] = datum
    rows.append(_row("GPS-SOURCE","UNKNOWN" if missing else "PASS","EVIDENCE_MISSING" if missing else "SEPARATE_FROZEN_SOURCES",
        "有独立来源尚缺" if missing else "目标、轨迹、标定和读出为分别冻结的文件",
        data={"sha256":lock["sha256"],"missing":missing,"origin":"synthetic"},
        locations=[_loc("CASE","/spec")]))
    target = material["target"]
    planned = _operation_list(target)
    desc = _readout_target(target)
    proof = None
    track = None
    align = None
    if {"trace","calibration"}<=material.keys():
        track = reconstruct_trace(material["trace"],material["calibration"])
        rows.append(_row("GPS-TRACE",track["status"],track["reason"],track["message"],
                        data={"operations":track.get("operations"),"evidence":track.get("evidence")},
                        witness=track.get("witness"),
                        locations=[_loc("trace",(track.get("witness") or {}).get("location","/events"))],
                        kind="WORKFLOW"))
        if track["status"]=="PASS":
            diff = _exact_diff(target,track,planned)
            if diff:
                align = "FAIL"
                rows.append(_row("GPS-ALIGN","FAIL","OPERATION_MISMATCH","发现目标与独立轨迹的首个失配",
                    witness=diff,locations=[_loc("target",diff["target_path"]),
                                            _loc(diff.get("payload_role","trace"),diff["payload_path"])],
                    kind="WORKFLOW"))
                proof_result = _phase_counterproof(diff)
                if proof_result:
                    audit,proof = proof_result
                    rows.append(audit)
            else:
                align = "PASS"
                rows.append(_row("GPS-ALIGN","PASS","EXACT_TRACE_ALIGNED",
                    "流形、泵初值、操作顺序、时窗、跃迁和圆周相位一致",
                    data={"compared_operations":[op["id"] for op in planned]},kind="WORKFLOW"))
    else:
        rows.append(_row("GPS-TRACE","UNKNOWN","RECONSTRUCTION_INPUT_MISSING",
                         "缺少原始事件或独立通道标定",locations=[_loc("CASE","/spec")],kind="WORKFLOW"))
    observation = None
    if "readout" in material:
        counts = dict(material["readout"])
        binding = counts.pop("trace_sha256",None)
        counts.pop("schema_version")
        if "trace" not in material or binding!=lock["sha256"]["trace"]:
            rows.append(_row("GPS-MEASURE","UNKNOWN","READOUT_UNPAIRED","联合计数与该轨迹摘要未配对",
                            locations=[_loc("readout","/trace_sha256")]))
        else:
            result = evaluate_measurement(counts)
            # Role labels are verified against the frozen operational convention.
            if desc["kernel"]!=counts.get("kernel"):
                result = {**result,"status":"UNKNOWN","reason":"KERNEL_MISMATCH",
                          "message":"理论目标与计数使用不同的测量核","lean":None}
            elif desc["herald_count"]!=counts.get("herald_count") and result["status"]=="PASS":
                result = {**result,"status":"FAIL","reason":"CONDITION_MISMATCH",
                          "message":"计数选择的 herald 条件与理论目标不同","lean":None,
                          "witness":{"theory":desc["herald_count"],"counts":counts.get("herald_count")}}
            elif (desc["herald_mode"],desc["signal_mode"])!=("H","S") and result["status"]=="PASS":
                result = {**result,"status":"FAIL","reason":"ROLE_MISMATCH",
                          "message":"理论目标的 herald 与 signal 角色和规定不一致","lean":None}
            if result["status"]=="PASS":
                impossible = next((r for r in counts["joint_counts"] if r["count"]>0 and
                                   r["H"]+r["S"]>target["total_atoms"]),None)
                if impossible:
                    result = {**result,"status":"FAIL","reason":"COUNT_SECTOR_MISMATCH",
                              "message":"非零联合计数超出已声明的粒子数扇区",
                              "lean":None,"witness":impossible}
            rows.append(_row("GPS-MEASURE",result["status"],result["reason"],result["message"],
                            data=result.get("actual"),witness=result.get("witness"),
                            locations=[_loc("readout","/joint_counts")],kind="BOUND"))
            if result["status"]=="PASS":
                observation = result
                if proof is None:
                    audit,proof = _audit_row(result.get("lean"))
                    if audit:
                        rows.append(audit)
    if align=="PASS":
        try:
            theory = _simulation(planned,target["total_atoms"],"occupation")
            actual = _simulation(track["operations"],track["prepared_total"],"matrix")
        except UnsupportedGPS as exc:
            rows.append(_row("GPS-DYNAMICS","UNKNOWN","FROZEN_MODEL_UNSUPPORTED",str(exc),kind="NUMERIC"))
        else:
            a,b = _group(theory["joint"]),_group(actual["joint"])
            tv = sum(abs(a.get(k,0)-b.get(k,0)) for k in a.keys()|b.keys())/2
            passes = tv<=float(_q(desc["numeric_tolerance"],"numeric_tolerance"))
            rows.append(_row("GPS-DYNAMICS","PASS" if passes else "FAIL",
                "JOINT_DISTRIBUTION_MATCH" if passes else "JOINT_DISTRIBUTION_MISMATCH",
                "独立有限 Fock 路径比较两侧联合分布",
                data={"numerical_total_variation":tv,"theory":theory,"reconstructed":actual,
                      "conditional_error_note":"若有经验证的联合总变差界 ε，宇称偏差至多 3ε / 两侧 herald 概率下界"},
                witness=None if passes else {"numerical_total_variation":tv},
                kind="NUMERIC"))
            if passes and observation:
                rows.append(_observation_row(desc,theory,actual,observation,counts["joint_counts"]))
    if all(r["status"]=="PASS" for r in rows):
        existing = {r["id"] for r in rows}
        for id in ("GPS-OBS","LEAN-001"):
            if id not in existing:
                rows.append(_row(id,"UNKNOWN","CHAIN_INCOMPLETE","条件观测或 Lean 计数证据未建立"))
    return _result(rows,sources,proof)
