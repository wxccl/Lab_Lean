"""Run the installed public CLI against separately supplied benchmark truth."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from time import monotonic

if __package__:
    from .split import contained, digest, fingerprints, load_json, read_manifest, verify_isolation
else:
    from split import contained, digest, fingerprints, load_json, read_manifest, verify_isolation


FIELD_LOCATIONS = {
    "goal.quantity":"goal.location",
    "goal.nominal":"goal.location",
    "goal.tolerance":"goal.location",
    "goal.model":"goal.model_location",
    "calibration.lo":"calibration.location",
    "calibration.hi":"calibration.location",
    "calibration.unit":"calibration.location",
    "pulse.channel":"pulse.on_location",
    "pulse.start":"pulse.on_location",
    "pulse.end":"pulse.off_location",
    "pulse.unit":"pulse.on_location",
}
VERDICTS = {"PASS":0,"FAIL":1,"UNKNOWN":2,"INVALID":3,"ERROR":3}
POSITION_KEYS = ("path","line","page","span")


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False)+"\n",
                    encoding="utf-8")


def metric(numerator, denominator):
    return {"numerator":numerator,"denominator":denominator,
            "rate":numerator/denominator if denominator else None}


def field_value(project, dotted):
    value = project
    for key in dotted.split("."):
        value = value.get(key) if isinstance(value,dict) else None
    return value


def normalize_location(raw, sources):
    if not isinstance(raw,dict):
        return {}
    by_id = {item["id"]:item["path"] for item in (sources or [])}
    path = raw.get("path",by_id.get(raw.get("source_id")))
    result = {key:raw[key] for key in ("line","page","span") if key in raw}
    if isinstance(path,str):
        result["path"] = path.replace("\\","/").removeprefix("source/")
    return result


def contains_position(expected, actual):
    return all(actual.get(key)==value for key,value in expected.items())


def score_fields(project, labels, ontology):
    rows = []
    for name in sorted(ontology):
        label = labels.get(name)
        value = field_value(project,name)
        if name not in labels and value is None:
            continue
        location = normalize_location(field_value(project,FIELD_LOCATIONS[name]),project.get("sources"))
        expected = label.get("value") if label is not None else None
        expected_location = label.get("location",{}) if label is not None else {}
        value_match = value is not None and type(value) is type(expected) and value==expected
        correct = value_match and contains_position(expected_location,location)
        rows.append({"field":name,"value":value,"expected":expected,"location":location,
                     "expected_location":expected_location,"correct":correct,"value_match":value_match,
                     "emitted":value is not None,"required":label is not None and expected is not None})
    return rows


def score_root(report, expected):
    if expected is None:
        return None
    roots = report.get("root_causes",[])
    findings = {row["id"]:row for row in report.get("findings",[])}
    positions = {key:expected[key] for key in POSITION_KEYS if key in expected}

    def match(root, exact):
        if root != expected["id"]:
            return False
        if not positions or not exact:
            return True
        return any(contains_position(positions,normalize_location(loc,report.get("sources")))
                   for loc in findings.get(root,{}).get("locations",[]))

    return {"expected":expected,"actual":roots,
            "first_id":bool(roots and match(roots[0],False)),
            "first_position":bool(roots and match(roots[0],True)),
            "top3_position":any(match(root,True) for root in roots[:3]),
            "strict_location_required":bool(positions),
            "actual_first_locations":[normalize_location(loc,report.get("sources"))
                                      for loc in findings.get(roots[0],{}).get("locations",[])]
                                      if roots else []}


def aggregate(rows):
    fields = [field for row in rows for field in row["fields"]]
    nodes = [row["root"] for row in rows if row["root"] is not None]
    strict = [node for node in nodes if node["strict_location_required"]]
    correct = sum(r["correct"] for r in fields)
    emitted = sum(r["emitted"] for r in fields)
    required = sum(r["required"] for r in fields)
    confusion = defaultdict(Counter)
    for row in rows:
        confusion[row["expected"]][row["actual"]] += 1
    def errors(expected, result):
        return metric(confusion[expected][result],sum(confusion[expected].values()))
    return {
        "cases":len(rows),"families":len({row["family"] for row in rows}),
        "verdict_agreement":metric(sum(row["actual"]==row["expected"] for row in rows),len(rows)),
        "field_precision":metric(correct,emitted),"field_recall":metric(correct,required),
        "field_value_only_precision":metric(sum(row["value_match"] for row in fields),emitted),
        "unlabelled_assertions":metric(sum(r["emitted"] and not r["required"] for r in fields),emitted),
        "false_pass_on_fail":errors("FAIL","PASS"),
        "false_pass_on_unknown":errors("UNKNOWN","PASS"),
        "false_pass_on_invalid":errors("INVALID","PASS"),
        "false_reject_on_pass":errors("PASS","FAIL"),
        "unknown_on_pass":errors("PASS","UNKNOWN"),
        "first_root_id":metric(sum(row["first_id"] for row in nodes),len(nodes)),
        "first_root_and_location":metric(sum(row["first_position"] for row in strict),len(strict)),
        "top3_root_and_location":metric(sum(row["top3_position"] for row in strict),len(strict)),
        "repeat_agreement":metric(sum(row["reproducible"] is True for row in rows),
                                  sum(row["reproducible"] is not None for row in rows)),
        "confusion":{key:dict(vals) for key,vals in confusion.items() if vals},
    }


def invoke(executable, args, directory, name):
    env = dict(os.environ, PYTHONUTF8="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    command = [*executable,*map(str,args)]
    started = monotonic()
    try:
        process = subprocess.run(command,cwd=directory,env=env,stdin=subprocess.DEVNULL,
                                 capture_output=True,encoding="utf-8",errors="replace",timeout=180)
        code, stdout, stderr = process.returncode,process.stdout,process.stderr
    except subprocess.TimeoutExpired as exc:
        code = None
        stdout = (exc.stdout or b"").decode("utf-8",errors="replace")
        stderr = "TIMEOUT"
    log = {"command":command,"exit_code":code,"elapsed_seconds":round(monotonic()-started,6)}
    save(directory/(name+".run.json"),log)
    (directory/(name+".stdout")).write_text(stdout,encoding="utf-8")
    (directory/(name+".stderr")).write_text(stderr,encoding="utf-8")
    return code,stdout


def mutate(root, operation):
    if operation is None:
        return
    spec = load_json(root/"project.json")
    if operation == "claim-inject":
        spec["status"] = "PASS"
        save(root/"project.json",spec)
    else:
        candidates = [row for row in spec["sources"] if row["path"].lower().endswith(".py")]
        if not candidates:
            raise ValueError("source-stale fixture needs a frozen Python source")
        path = contained(root,candidates[0]["path"])
        with path.open("ab") as stream:
            stream.write(b"\n")


def run_case(case, original, directory, executable, repetitions):
    directory.mkdir()
    baseline = fingerprints(original)
    observations = []
    for trial in range(repetitions):
        run = directory/f"run-{trial+1}"
        run.mkdir()
        container = run/"input"
        container.mkdir()
        copied = container/original.name
        if original.is_file():
            shutil.copyfile(original,copied)
        else:
            shutil.copytree(original,copied)
        project_data = {}
        project = run/"project.lab"
        formal_code = None
        report = {}
        code = None
        if case["command"]=="formalize-check":
            formal_code,_ = invoke(executable,["formalize",copied,"--out",project],run,"formalize")
            if formal_code==0:
                project_data = load_json(project/"project.json")
                mutate(project,case.get("mutation"))
        else:
            project = copied
        if case["command"]=="check" or formal_code==0:
            code,stdout = invoke(executable,["check",project,"--json"],run,"check")
            try:
                report = json.loads(stdout)
                if not isinstance(report,dict):
                    raise ValueError("expected JSON object")
            except (json.JSONDecodeError,ValueError):
                report = {}
        actual = report.get("overall","NOT_RUN" if formal_code not in (None,0) else "ERROR")
        if report and (actual not in VERDICTS or VERDICTS[actual]!=code or report.get("exit_code")!=code):
            actual = "ERROR"
        observations.append({"formalize_exit":formal_code,"check_exit":code,"actual":actual,
                             "project":project_data,"report":report})
    if fingerprints(original)!=baseline:
        raise ValueError("benchmark source bytes changed during run")
    first = observations[0]
    stable = all(obs==first for obs in observations[1:]) if repetitions>1 else None
    return first,stable,baseline,[obs["actual"] for obs in observations]


def load_gold(path, ids):
    data = load_json(path)
    if not isinstance(data,dict) or type(data.get("schema_version")) is not int or data["schema_version"]!=1:
        raise ValueError("gold must be a v1 JSON object")
    cases = data.get("cases")
    if not isinstance(cases,dict) or set(cases)!=ids:
        raise ValueError("gold case IDs must match the selected corpus")
    for case in cases.values():
        if not isinstance(case,dict) or case.get("verdict") not in VERDICTS:
            raise ValueError("invalid gold verdict")
        if not isinstance(case.get("fields",{}),dict) or set(case.get("fields",{}))-FIELD_LOCATIONS.keys():
            raise ValueError("gold includes unknown extraction slots")
        for label in case.get("fields",{}).values():
            if not isinstance(label,dict) or "value" not in label or not isinstance(label.get("location",{}),dict):
                raise ValueError("invalid gold field")
            if set(label.get("location",{}))-set(POSITION_KEYS):
                raise ValueError("invalid gold location")
        root = case.get("root")
        if root is not None and (not isinstance(root,dict) or not root.get("id")
                                 or set(root)-set(POSITION_KEYS)-{"id"}):
            raise ValueError("invalid gold root")
        if type(case.get("critical",False)) is not bool:
            raise ValueError("critical must be boolean")
    return cases


def evaluate(manifest, gold, output, *, executable, repeats=2, against=None):
    data = read_manifest(manifest)
    manifests = [(manifest,data)]
    if against:
        manifests.append((against,read_manifest(against)))
    isolation = verify_isolation(manifests)
    if any(case["split"]=="blind" for case in data["cases"]) and isolation["status"]!="PASS":
        raise ValueError("blind evaluation requires a development comparator")
    cases = data["cases"]
    truth = load_gold(gold,{case["id"] for case in cases})
    ontology = {field for label in truth.values() for field in label.get("fields",{})}
    output.mkdir(parents=True)
    rows = []
    for case in cases:
        label = truth[case["id"]]
        source = contained(manifest.parent,case["input"])
        if any(path.resolve()==source.resolve() or
               source.is_dir() and path.resolve().is_relative_to(source.resolve())
               for path in (gold,manifest,output)):
            raise ValueError("benchmark inputs may not include the score key, manifest, or output")
        observed,reproducible,hashes,verdicts = run_case(case,source,output/case["id"],executable,repeats)
        rows.append({"id":case["id"],"family":case["family"],"split":case["split"],
                     "source_kind":case["source_kind"],"expected":label["verdict"],
                     "actual":observed["actual"],"trial_verdicts":verdicts,
                     "critical":label.get("critical",False),
                     "formalize_exit":observed["formalize_exit"],"check_exit":observed["check_exit"],
                     "fields":score_fields(observed["project"],label.get("fields",{}),ontology)
                              if case["command"]=="formalize-check" else [],
                     "root":score_root(observed["report"],label.get("root")),
                     "reproducible":reproducible,"input_sha256":hashes})
    critical = [row for row in rows if row["critical"] and
                (row["actual"]!=row["expected"] or row["reproducible"] is False
                 or row["root"] is not None and not row["root"]["first_position"])]
    dangerous = [row for row in rows if "PASS" in row["trial_verdicts"] and row["expected"]!="PASS"]
    result = {"schema_version":1,"manifest_sha256":digest(manifest),"gold_sha256":digest(gold),
              "isolation":isolation,"field_ontology":sorted(ontology),"repeats":repeats,
              "overall":aggregate(rows),"by_source_kind":{},"by_split":{},"by_family":{},
              "gate":{"status":"FAIL" if critical or dangerous else "PASS",
                      "critical_mismatches":[row["id"] for row in critical],
                      "dangerous_false_passes":[row["id"] for row in dangerous]},
              "cases":rows}
    for key,dest in (("source_kind","by_source_kind"),("split","by_split"),("family","by_family")):
        result[dest] = {value:aggregate([row for row in rows if row[key]==value])
                        for value in sorted({row[key] for row in rows})}
    save(output/"score.json",result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest",required=True,type=Path)
    parser.add_argument("--gold",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    parser.add_argument("--against",type=Path)
    parser.add_argument("--lab",type=Path)
    parser.add_argument("--repeat",type=int,default=2)
    args = parser.parse_args()
    if not 1<=args.repeat<=5:
        parser.error("--repeat must be 1–5")
    if args.lab and not args.lab.resolve().is_file():
        parser.error("--lab must point to a local executable file")
    executable = [str(args.lab.resolve())] if args.lab else [sys.executable,"-m","lab"]
    try:
        report = evaluate(args.manifest.resolve(),args.gold.resolve(),args.out.resolve(),
                          executable=executable,repeats=args.repeat,
                          against=args.against.resolve() if args.against else None)
    except (ValueError,OSError,KeyError) as exc:
        print(f"Benchmark invalid: {exc}",file=sys.stderr)
        return 2
    print(json.dumps({"score":str(args.out/"score.json"),"overall":report["overall"],
                      "gate":report["gate"]["status"]},ensure_ascii=False))
    return 0 if report["gate"]["status"]=="PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
