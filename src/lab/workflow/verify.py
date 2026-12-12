"""Integrate bounded workflow exploration and independent resource replay."""
from collections.abc import Mapping
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

from lab.contract import read_json
from lab.suite.hdf import canonical
from lab.suite.profile import read_profile
from lab.suite.request import parse_requests, read_script

from .batch import explore_batch
from .resources import check_schedule


MAX_STATES = 20000
MAX_REPLAY_ROWS = 1000000
MAX_TASK_TEMPLATES = 1024
IDENTIFIER = re.compile(r"[A-Za-z0-9_.-]{1,96}")


def _named_object(value, field):
    if not isinstance(value, dict) or not all(IDENTIFIER.fullmatch(key) for key in value):
        raise ValueError(f"{field} 需要以标识符为键的 JSON 对象")
    return value


def _safe_child(root, relative):
    if (not isinstance(relative, str) or not relative or "\\" in relative
            or ":" in relative or any(ord(c)<32 for c in relative)):
        raise ValueError("shot 请求需使用项目内的相对路径")
    parts = PurePosixPath(relative)
    if parts.is_absolute() or any(part in (".","..") for part in parts.parts):
        raise ValueError("shot 请求路径越出项目")
    cursor = root
    for part in parts.parts:
        cursor /= part
        if cursor.is_symlink() or getattr(cursor,"is_junction",lambda:False)():
            raise ValueError("shot 请求路径不能经过链接")
    return cursor


def _profile_revision(profile):
    return "sha256:" + sha256(canonical(profile)).hexdigest()


def _issue(status, reason, message, *, location=None, details=None):
    return {"status":status,"reason":reason,"message":message,
            "location":location,"details":details}


def _load_shot_events(root, bindings, profile):
    """Reuse the Suite request parser. Store only requested events, not measured evidence."""
    result = {}
    gaps = []
    if bindings and profile is None:
        gaps.append(_issue("UNKNOWN","SHOT_PROFILE_MISSING","shot 请求缺少已固定的 Suite 时基和设备映射"))
        return result, gaps
    for id,spec in bindings.items():
        if not isinstance(spec,dict) or "source" not in spec or set(spec) - {"source","globals"}:
            raise ValueError(f"shot_inputs.{id} 需要 source 和可选 globals")
        path = _safe_child(root,spec["source"])
        if path.suffix.lower() != ".py":
            raise ValueError(f"shot_inputs.{id} 需要 .py 时序源码")
        try:
            expanded = read_json(_safe_child(root,spec["globals"])) if "globals" in spec else {}
            if not isinstance(expanded,dict):
                raise ValueError("展开值需为 JSON 对象")
            source,_ = read_script(path)
        except OSError:
            gaps.append(_issue("UNKNOWN","SHOT_SOURCE_MISSING","缺少 shot 来源或展开参数文件",
                               location=f"shot_inputs.{id}"))
            continue
        events,error = parse_requests(source,profile["tick_ns"],expanded_globals=expanded,config=profile)
        if error:
            gaps.append(_issue("UNKNOWN","SHOT_STATIC_GAP",error["message"],
                               location=f"{spec['source']}:{error['line']}"))
        else:
            result[id] = events
    return result, gaps


def _prepare_schedule(schedule, transitions, *, shots, profile):
    if not isinstance(schedule,dict) or set(schedule) - {"resources","transition_tasks"}:
        raise ValueError("schedule 需要 resources 和 transition_tasks")
    inventory = _named_object(schedule.get("resources",{}),"schedule.resources")
    templates = _named_object(schedule.get("transition_tasks",{}),"schedule.transition_tasks")
    if any(not isinstance(row,dict) for row in inventory.values()):
        raise ValueError("每项资源必须是对象")
    phase_ids = {edge["id"] for edge in transitions}
    if set(templates) - phase_ids:
        raise ValueError("调度包含不存在的转移 ID")
    gaps = []
    for edge in sorted(phase_ids - templates.keys()):
        gaps.append(_issue("UNKNOWN","TRANSITION_TASKS_UNKNOWN","缺少该转移的占用计划",
                           location=f"schedule.transition_tasks.{edge}"))
    if any(not isinstance(tasks,list) for tasks in templates.values()):
        raise ValueError("每条转移的任务必须是列表")
    if sum(map(len,templates.values())) > MAX_TASK_TEMPLATES:
        raise ValueError("任务模板超过上限")
    # Validate resource definitions even when no events are reached.
    check_schedule({"resources":inventory,"tasks":[]},suite_profile=profile)
    for edge,tasks in templates.items():
        known_ids = set()
        for task in tasks:
            if not isinstance(task,dict) or set(task)-{"id","start","end","after","uses","shot"}:
                raise ValueError(f"转移 {edge} 的任务字段无效")
            id = task.get("id")
            if not isinstance(id,str) or not IDENTIFIER.fullmatch(id) or id in known_ids:
                raise ValueError(f"转移 {edge} 含无效或重复的任务 ID")
            known_ids.add(id)
            a,b = task.get("start"), task.get("end")
            uses,depends = task.get("uses", []), task.get("after", [])
            if (type(a) is not int or type(b) is not int or not 0 <= a < b <= 10**12
                    or not isinstance(uses,list) or not all(isinstance(u,dict) for u in uses)
                    or not isinstance(depends,list) or not all(isinstance(d,str) for d in depends)):
                raise ValueError(f"任务 {edge}/{id} 的窗口、占用或依赖无效")
            if "shot" in task and (not isinstance(task["shot"],str) or task["shot"] not in shots):
                raise ValueError(f"任务 {edge}/{id} 引用未声明的 shot")
        for task in tasks:
            if set(task.get("after",[])) - known_ids:
                raise ValueError(f"任务 {edge}/{task['id']} 的依赖不属于同一转移")
    return inventory, templates, gaps


def _shot_fit(task, shot_events, inventory, location):
    if "shot" not in task:
        return None
    events = shot_events.get(task["shot"])
    if events is None:
        return _issue("UNKNOWN","SHOT_TRACE_MISSING","该任务缺少可核对的请求轨迹",location=location)
    duration = task["end"] - task["start"]
    ports = {inventory.get(use.get("resource"),{}).get("channel") for use in task.get("uses",[])
             if isinstance(use.get("resource"),str)}
    for event in events:
        if event["tick"] >= duration:
            return _issue("FAIL","SHOT_OUTSIDE_TASK","请求边沿超出已声明的任务窗口",
                          location=location,details={"event":event,"duration_ticks":duration})
        if event["channel"] not in ports:
            return _issue("UNKNOWN","SHOT_PORT_UNBOUND","请求通道没有对应的批次资源占用",
                          location=location,details={"event":event})
    return None


class ResourceReplay:
    """Evaluate every visited path prefix on one shared batch time axis."""
    def __init__(self, inventory, templates, profile, shot_events, acquisition_edges, gaps, *,
                 budget, profile_matches):
        self.inventory = inventory
        self.templates = templates
        self.profile = profile
        self.shot_events = shot_events
        self.acquisition_edges = acquisition_edges
        self.unknown = gaps[0] if gaps else None
        self.failure = None
        self.prefixes = 0
        self.rows = 0
        self.max_release = 0
        self.budget = budget
        self.profile_matches = profile_matches

    def _observe(self, result, path):
        if result["status"] == "FAIL" and self.failure is None:
            self.failure = {**result,"path":list(path)}
        elif result["status"] == "UNKNOWN" and self.unknown is None:
            self.unknown = {**result,"path":list(path)}

    def observe(self,path):
        if self.failure or self.rows > MAX_REPLAY_ROWS or not self.profile_matches:
            return
        self.prefixes += 1
        expanded = []
        for ordinal,step in enumerate(path):
            edge,start,end = step["transition"],step["start_tick"],step["end_tick"]
            tasks = self.templates.get(edge,())
            if edge in self.acquisition_edges and not any(t.get("uses") for t in tasks):
                self._observe(_issue("UNKNOWN","ACQUIRE_USAGE_MISSING",
                                     "正式采集没有已声明的设备占用",
                                     location=f"schedule.transition_tasks.{edge}"),path)
            for task in tasks:
                location = f"schedule.transition_tasks.{edge}.{task['id']}"
                if task["end"] > end-start:
                    self._observe(_issue("FAIL","TASK_OUTSIDE_TRANSITION",
                                         "任务结束时刻超出可达转移的时间窗口",
                                         location=location,details={"task":task["id"],
                                         "task_end_offset":task["end"],"transition_duration":end-start}),path)
                    return
                fit = _shot_fit(task,self.shot_events,self.inventory,location)
                if fit:
                    self._observe(fit,path)
                    if self.failure:
                        return
                prefix = f"{ordinal}.{edge}."
                expanded.append({
                    "id":prefix+task["id"],"start":start+task["start"],"end":start+task["end"],
                    "after":[prefix+dep for dep in task.get("after",[])],
                    "uses":task.get("uses",[]),
                })
        self.rows += len(expanded)
        if self.rows > MAX_REPLAY_ROWS:
            self._observe(_issue("UNKNOWN","REPLAY_LIMIT","资源重放达到任务行上限"),path)
            return
        if expanded:
            result = check_schedule({"resources":self.inventory,"tasks":expanded,
                                     "budget_ticks":self.budget},
                                    suite_profile=self.profile)
            details = result["details"]
            self.max_release = max(self.max_release, details.get("resource_release_min_tick",0))
            loc = result["location"]
            task_location = re.match(r"/tasks/([0-9]+)(/.*)?$",loc)
            if task_location:
                index = int(task_location.group(1))
                ordered_tasks = [template for step in path for template in
                                 ((step["transition"], t["id"]) for t in
                                  self.templates.get(step["transition"],()))]
                edge,id = ordered_tasks[index]
                result = {**result,"location":f"/schedule/transition_tasks/{edge}/{id}"}
            self._observe(result,path)

    def result(self, batch):
        if self.failure:
            return self.failure
        if self.unknown:
            return self.unknown
        if batch["status"] != "PASS":
            return _issue("UNKNOWN","PATH_COVERAGE_INCOMPLETE","批次路径未全量穷举，资源检查只覆盖已重放前缀")
        return _issue("PASS","REPLAY_OK","在全部已声明可达路径上重放，占用、并行和恢复约束均满足")


def _finding(id,result,filename):
    location = result.get("location")
    details = result.get("details")
    witness = result.get("witness")
    if witness and id=="BATCH-001" and not location:
        location = (f"/workflow/transitions/{witness['transition']}"
                    if witness.get("transition") else f"/workflow/states/{witness['state']}")
    if result["status"] == "FAIL" and not witness:
        witness = {"reason":result.get("reason"),"details":details,"path":result.get("path",[])}
    return {"id":id,"status":result["status"],"message":result["message"],
            "locations":[{"source_id":"BATCH",**({"span":location} if isinstance(location,str) else {})}],
            "actual":{"reason":result.get("reason"),"details":details},
            "witness":witness,"evidence_kind":"WORKFLOW",
            "recheck":f'lab check "{filename}" --explain {id}'}


def evaluate_workflow(source: Path, suite_profile_path: Path | None = None):
    project = read_json(source)
    if not isinstance(project,Mapping) or set(project)-{
        "schema_version","profile","profile_revision","max_states","workflow","schedule","shot_inputs"
    }:
        raise ValueError("批次项目字段无效")
    if type(project.get("schema_version")) is not int or project["schema_version"]!=1 or project.get("profile")!="batch-v1":
        raise ValueError("批次项目需要 schema_version=1 和 profile=batch-v1")
    revision = project.get("profile_revision")
    if not isinstance(revision,str) or not revision or len(revision)>140:
        raise ValueError("批次需声明具体配置版本")
    limit = project.get("max_states",MAX_STATES)
    if type(limit) is not int or not 1 <= limit <= MAX_STATES:
        raise ValueError(f"max_states 必须为 1–{MAX_STATES} 的整数")
    workflow = project.get("workflow")
    if not isinstance(workflow,dict) or not isinstance(workflow.get("transitions"),list) or not isinstance(workflow.get("states"),dict):
        raise ValueError("批次需有状态和转移")
    if any(not isinstance(edge,dict) or not isinstance(edge.get("id"),str)
           or not IDENTIFIER.fullmatch(edge["id"]) or not isinstance(edge.get("from"),str)
           for edge in workflow["transitions"]):
        raise ValueError("转移 ID 或起始状态无效")
    profile = read_profile(suite_profile_path) if suite_profile_path else None
    gaps = []
    profile_matches = profile is None or revision == _profile_revision(profile)
    if not profile_matches:
        gaps.append(_issue("UNKNOWN","PROFILE_REVISION_MISMATCH","批次配置摘要与独立 Suite profile 不一致",
                           location="profile_revision",
                           details={"expected":_profile_revision(profile),"declared":revision}))
    shot_inputs = _named_object(project.get("shot_inputs",{}),"shot_inputs")
    shot_events,shot_gaps = _load_shot_events(source.parent,shot_inputs,profile)
    inventory,templates,plan_gaps = _prepare_schedule(project.get("schedule"),workflow["transitions"],
                                                      shots=shot_inputs,profile=profile)
    phases = {name:row.get("phase") for name,row in workflow["states"].items() if isinstance(row,dict)}
    acquires = {edge["id"] for edge in workflow["transitions"] if phases.get(edge["from"])=="acquire"}
    replay = ResourceReplay(inventory,templates,profile,shot_events,acquires,gaps+shot_gaps+plan_gaps,
                            budget=workflow.get("budget_ticks"),profile_matches=profile_matches)
    batch = explore_batch(workflow,profile_revision=revision,max_states=limit,
                          on_transition=replay.observe)
    if batch["status"]=="INVALID":
        raise ValueError(batch["message"])
    resources = replay.result(batch)
    batch["details"] = {key:batch[key] for key in batch if key not in {"message","witness","reason","status"}}
    if resources["status"]=="PASS":
        worst = batch.get("worst_duration_ticks")
        resources["details"] = {"resource_prefixes_replayed":replay.prefixes,
                                "worst_release_tick":replay.max_release,
                                "worst_batch_and_release_ticks":max(worst or 0,replay.max_release)}
    findings = [_finding("BATCH-001",batch,source.name),_finding("RESOURCE-001",resources,source.name)]
    findings.append({"id":"EMP-001","status":"NOT_RUN","message":"证据范围为离线批次模型与排程",
                     "locations":[],"evidence_kind":"EMPIRICAL"})
    statuses = {row["status"] for row in findings[:2]}
    overall = "FAIL" if "FAIL" in statuses else ("UNKNOWN" if statuses!={"PASS"} else "PASS")
    failures = [row for row in findings if row["status"]=="FAIL"]
    def failure_order(row):
        witness = row["witness"] or {}
        path = witness.get("path",[]) if isinstance(witness,dict) else []
        return len(path)
    first = min(failures,key=failure_order) if failures else None
    roots = [row["id"] for row in findings[:2] if row["status"]!="PASS"]
    if first:
        roots = [first["id"]] + [id for id in roots if id!=first["id"]]
    analysis = {**batch["details"],"status":batch["status"],"reason":batch["reason"]}
    analysis["worst_batch_and_release_ticks"] = ((resources["details"] or {}).get("worst_batch_and_release_ticks")
                                                  if resources["status"]=="PASS" else None)
    analysis["resource_prefixes_replayed"] = replay.prefixes
    analysis["resource_task_rows_replayed"] = replay.rows
    return {"schema_version":1,"profile":"batch-v1","technical":"OK","overall":overall,
            "exit_code":{"PASS":0,"FAIL":1,"UNKNOWN":2}[overall],
            "checked_scope":"FULL" if overall=="PASS" else "PARTIAL",
            "scope":"批次可达性、标定准入、调度见证及资源占用",
            "sources":[{"id":"BATCH","path":source.name}],"required":["BATCH-001","RESOURCE-001"],
            "findings":findings,"root_causes":roots,"analysis":analysis,
            "first_violation":{"id":first["id"],"reason":first["actual"]["reason"],
                               **first["witness"]} if first else None}
