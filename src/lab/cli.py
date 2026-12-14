"""The two research-facing entry points."""
import argparse
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path

from .contract import (PROFILE, make_lock, read_json, validate_lock,
                       validate_project, write_json)
from .render_lean import render_model


def _arguments(argv):
    parser = argparse.ArgumentParser(prog="lab", description="Offline labscript research checks")
    commands = parser.add_subparsers(dest="command", required=True)
    formalize = commands.add_parser("formalize", help="turn a paper or timing script into a project")
    formalize.add_argument("input", type=Path)
    formalize.add_argument("--out", type=Path)
    formalize.add_argument("--entry", help="select a relative entry when inputs conflict")
    formalize.add_argument("--profile", default=PROFILE, choices=[PROFILE])
    check = commands.add_parser("check", help="check a project without an AI model")
    check.add_argument("project", type=Path)
    check.add_argument("--only", metavar="CLAIM_ID")
    check.add_argument("--explain", metavar="CLAIM_ID")
    check.add_argument("--expect-sha256", metavar="SHA256",
                       help="caller-approved hash of the original study-v1 manifest")
    check.add_argument("--json", action="store_true", dest="json_output")
    check.add_argument("--shot", type=Path, help="historical Suite HDF5 for a Python input")
    check.add_argument("--suite-profile", type=Path, help="independent Suite device profile")
    check.add_argument("--globals", type=Path, dest="run_globals",
                       help="independently frozen expanded values, JSON or HDF5")
    check.add_argument("--connection", type=Path, help="independent Suite connection-table HDF5")
    check.add_argument("--out", type=Path, help="local report directory for a Suite, batch or science check")
    return parser.parse_args(argv)


def _link(path):
    return path.is_symlink() or getattr(path, "is_junction", lambda: False)()


def _write_text(path, content):
    path.write_text(content, encoding="utf-8")


def _write_project(root, project, target_name):
    write_json(root / "project.json", project)
    write_json(root / "lock.json", make_lock(project))
    write_json(root / "gaps.json", project["gaps"])
    for folder in ("spec", "claims", "proofs", "sim", "suite", "evidence"):
        (root / folder).mkdir()
    write_json(root / "spec" / "model.json", {
        "goal": project["goal"], "calibration": project["calibration"]})
    write_json(root / "suite" / "requested-pulse.json", project["pulse"])
    _write_text(root / "claims" / "README.md",
                "# 核验义务\n\n检查器从所选配置和冻结来源独立生成义务。"
                "运行 check 获得声明、实际证据和未闭合义务。\n")
    _write_text(root / "proofs" / "README.md",
                "# 证明\n\n此配置由检查器调用随发行包安装的 Lean 库。"
                "Model.lean 是根据来源事实生成的可审阅模型。"
                "查看报告的 LEAN 证据和公理清单。\n")
    _write_text(root / "proofs" / "Model.lean", render_model(project))
    _write_text(root / "sim" / "README.md",
                "# 模型\n\n当前合成配置用共振固定轴方波模型，θ/π = w/p。"
                "本目录没有额外数值仿真，也没有设备响应模型。\n")
    _write_text(root / "evidence" / "README.md",
                "# 证据\n\n源文件快照和摘要见 source/manifest.json。"
                "本轮核验结果见运行时写出的 report/。\n")
    gap_text = "\n".join("- " + item["message"] for item in project["gaps"][:3])
    gap_text = gap_text or "来源抽取未报告缺口。运行检查以了解通过范围。"
    _write_text(root / "README.md",
                "# 实验核验项目\n\n范围为合成共振方脉冲的请求级时序和模型。"
                "时序输入表示请求。编译载荷、装置响应和实验测量不在此配置中。\n\n"
                "规范入口为 project.json，其他说明性视图随生成更新。"
                "补入证据后用 formalize 生成新快照。\n\n"
                "## 先核对\n\n" + gap_text + "\n\n"
                f'```text\nlab check "{target_name}"\n```\n')


def _formalize(args):
    from .formalize import generate

    original = args.input.expanduser().absolute()
    if _link(original):
        raise ValueError("请提供实际输入文件或目录")
    source = original.resolve(strict=True)
    stem = source.name if source.is_dir() else source.stem
    requested = (args.out or (Path.cwd() / (stem + ".lab"))).expanduser().absolute()
    if requested.exists() or _link(requested):
        raise ValueError("输出已存在。请使用 --out 指定新目录")
    parent = requested.parent.resolve(strict=True)
    target = parent / requested.name
    if source.is_dir() and target.is_relative_to(source):
        raise ValueError("请将生成项目放在输入目录之外")
    staging = Path(tempfile.mkdtemp(prefix=".lab-stage-", dir=parent))
    try:
        if source.suffix.lower() == ".json" and source.is_file():
            from .study import generate_study

            if args.entry or any(_link(part) for part in original.parents):
                raise ValueError("研究清单需要明确输入，不能配合 --entry 或路径重定向")
            source_count, gap_count = generate_study(source, staging)
        else:
            project = validate_project(staging, generate(source, staging,
                                                          entry=args.entry, profile=args.profile))
            _write_project(staging, project, target)
            source_count, gap_count = len(project["sources"]), len(project["gaps"])
        try:
            target.mkdir()
        except FileExistsError as exc:
            raise ValueError("输出已存在。请使用 --out 指定新目录") from exc
        # Reserve the directory first so concurrent invocations cannot overwrite it.
        try:
            for path in sorted(staging.iterdir(), key=lambda x: x.name in {"project.json", "study.json"}):
                path.rename(target / path.name)
        except OSError:
            shutil.rmtree(target)
            raise
    finally:
        shutil.rmtree(staging)
    print(f"已生成 {target}。{source_count} 份来源，{gap_count} 个提取缺口。")
    print(f'检查命令  lab check "{target}"')
    return 0


def _fault(status, message, *, item="PROJECT-001"):
    code = 3 if status in {"INVALID", "ERROR"} else 2
    return {
        "schema_version": 1,
        "technical": status if code == 3 else "OK",
        "overall": status if code == 3 else "UNKNOWN",
        "checked_scope": "PARTIAL",
        "exit_code": code,
        "sources": [],
        "root_causes": [item],
        "findings": [{"id": item, "status": status, "message": message,
                      "locations": []}],
    }


def _persist_report(writer, directory, report, *, inputs=()):
    if (directory.exists() and not directory.is_dir()) or _link(directory):
        raise ValueError("报告路径不可写")
    directory.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".lab-report-", dir=directory.parent) as stage:
        temporary = Path(stage)
        writer(temporary, report)
        protected = {path.expanduser().resolve() for path in inputs if path is not None}
        for file in temporary.iterdir():
            target = directory / file.name
            if not file.is_file() or _link(file) or _link(target):
                raise ValueError("报告文件路径无效")
            if target.resolve() in protected:
                raise ValueError("报告文件不能覆盖输入")
            if target.exists():
                _validate_replacement(target, file)
        for file in temporary.iterdir():
            os.replace(file, directory / file.name)


def _validate_replacement(target, staged):
    """Do not replace unrelated inputs in a user-selected report directory."""
    if not target.is_file():
        raise ValueError("报告文件路径无效")
    if target.name == "report.json":
        previous = read_json(target)
        if isinstance(previous, dict) and {"overall", "findings", "checked_scope", "exit_code"} <= previous.keys():
            return
    elif target.name == "index.html":
        with target.open("rb") as stream:
            if "<title>LabLean 核验报告</title>".encode() in stream.read(512):
                return
    elif target.stat().st_size == staged.stat().st_size and target.read_bytes() == staged.read_bytes():
        return
    raise ValueError(f"报告目录已有同名文件 {target.name}，请使用独立目录")


def _check(args):
    from .check import evaluate, write_reports
    from .study import local_acceptance
    from .check.report import terminal

    project_root = args.project.expanduser().absolute()
    report_path = None
    excluded = []
    try:
        if _link(project_root):
            raise ValueError("请选择实际项目路径")
        project_root = project_root.resolve(strict=True)
        if project_root.is_dir() and (project_root / "project.json").exists():
            report_path = project_root / "report"
            project = validate_project(project_root, read_json(project_root / "project.json"))
            lock = validate_lock(read_json(project_root / "lock.json"))
            view = project_root / "proofs" / "Model.lean"
            if _link(view.parent) or _link(view):
                raise ValueError("生成的 Lean 模型必须是本项目内的文件")
            with view.open("rb") as handle:
                view_bytes = handle.read(32769)
            if view_bytes.decode("utf-8").replace("\r\n", "\n") != render_model(project):
                raise ValueError("proofs/Model.lean 与项目规格不一致。请根据来源重新生成")
            report = evaluate(project_root, project, lock, only=args.only)
            selection = project_root / "selection.json"
            if not _link(selection) and selection.is_file():
                diagnostic = read_json(selection)
                if isinstance(diagnostic, dict) and isinstance(diagnostic.get("excluded"), list):
                    excluded = [path for path in diagnostic["excluded"] if isinstance(path, str)]
        elif project_root.is_file() and project_root.suffix.lower() == ".lean":
            report = _fault("UNSUPPORTED", "裸 Lean 文件缺少研究目标和时序清单。可将论文与时序一起交给 formalize。")
        else:
            raise ValueError("找不到 project.json")
    except (ValueError, OSError) as exc:
        report = _fault("INVALID", str(exc))
    except Exception as exc:
        report = _fault("ERROR", f"检查器发生 {type(exc).__name__}")
    report["acceptance"] = local_acceptance(report, excluded)
    if report_path is not None:
        try:
            _persist_report(write_reports, report_path, report)
        except (OSError, ValueError) as exc:
            report = _fault("ERROR", f"无法写入本次报告。{exc}")
            report_path = None
        except Exception as exc:
            report = _fault("ERROR", f"报告生成器发生 {type(exc).__name__}")
            report_path = None
    if args.json_output:
        print(json.dumps(report, ensure_ascii=False, allow_nan=False))
    else:
        print(terminal(report, args.explain))
        if report_path:
            print(f"报告  {report_path / 'index.html'}")
    return report["exit_code"]


def _check_study(args):
    from .check.report import terminal, write_report
    from .study import check_study, local_acceptance

    root = args.project.expanduser().absolute()
    destination = (args.out or root / "report").expanduser().absolute()
    report_path = None
    try:
        if any((args.shot, args.run_globals, args.connection, args.suite_profile, args.only)):
            raise ValueError("研究清单固定全部实例。用 --explain 查看单项诊断")
        if any(_link(path) for path in (root, *root.parents, destination, *destination.parents)):
            raise ValueError("研究工程和报告需要实际本地路径")
        root = root.resolve(strict=True)
        destination = destination.resolve()
        if (str(destination).startswith(("\\", "//")) or not root.is_dir()
                or any(destination.is_relative_to(root / name) for name in ("source", "cases", "study.json"))
                or destination == root):
            raise ValueError("请选择独立的本地报告目录")
        report_path = destination
        report = check_study(root, args.expect_sha256)
    except (ValueError, OSError) as exc:
        report = _fault("INVALID", str(exc), item="SCOPE-001")
    except Exception as exc:
        report = _fault("ERROR", f"研究清单检查异常 {type(exc).__name__}", item="SCOPE-001")
    if "acceptance" not in report:
        report["acceptance"] = local_acceptance(report)
    if report_path is not None:
        try:
            _persist_report(write_report, report_path, report)
        except (OSError, ValueError) as exc:
            report = _fault("ERROR", f"无法写入研究报告。{exc}", item="SCOPE-001")
            report["acceptance"] = local_acceptance(report)
    if args.json_output:
        print(json.dumps(report, ensure_ascii=False, allow_nan=False))
    else:
        print(terminal(report, args.explain))
    return report["exit_code"]


def _check_suite(args):
    from .study import local_acceptance
    from .check.report import terminal, write_report
    from .suite.verify import evaluate_suite

    source = args.project.expanduser().absolute()
    destination = (args.out or (Path.cwd() / (source.stem + ".suite-report"))).expanduser().absolute()
    report_path = None
    try:
        if args.only:
            raise ValueError("Suite 核验需检查完整配对链。可用 --explain 展开单项诊断")
        if source.suffix.lower() != ".py":
            raise ValueError("Suite 核验的入口应为 Python 时序文件")
        # Never direct output to the UNC input share or through an NTFS redirect.
        if (str(destination).startswith(("\\\\","//")) or
                any(_link(part) for part in (destination,*destination.parents))):
            raise ValueError("请选择本地实际目录作为 --out")
        if destination in {p.expanduser().absolute() for p in
                           (source,args.shot,args.suite_profile,args.run_globals,args.connection)
                           if p is not None}:
            raise ValueError("报告目录不能覆盖输入")
        report_path = destination
        report = evaluate_suite(source, shot_path=args.shot, profile_path=args.suite_profile,
                                globals_path=args.run_globals, connection_path=args.connection)
    except (ValueError, OSError) as exc:
        report = _fault("INVALID", str(exc), item="SUITE-INPUT")
    except Exception as exc:
        report = _fault("ERROR", f"Suite 检查器发生 {type(exc).__name__}", item="SUITE-INPUT")
    report["acceptance"] = local_acceptance(report)
    if report_path is not None:
        try:
            _persist_report(write_report, report_path, report,
                            inputs=(source, args.shot, args.suite_profile, args.run_globals, args.connection))
        except (OSError, ValueError) as exc:
            report = _fault("ERROR", f"无法写入本次报告。{exc}", item="SUITE-INPUT")
            report_path = None
    if args.json_output:
        print(json.dumps(report,ensure_ascii=False,allow_nan=False))
    else:
        print(terminal(report,args.explain))
        if report_path:
            print(f"报告  {report_path / 'index.html'}")
    return report["exit_code"]


def _check_batch(args):
    from .study import local_acceptance
    from .check.report import terminal, write_report
    from .workflow.verify import evaluate_workflow

    source = args.project.expanduser().absolute()
    destination = (args.out or (Path.cwd() / (source.stem + ".batch-report"))).expanduser().absolute()
    report_path = None
    try:
        if any((args.shot,args.run_globals,args.connection,args.only)):
            raise ValueError("批次使用 JSON 输入。请在批次内绑定 shot 请求，用 --explain 展开诊断")
        if _link(source) or args.suite_profile and _link(args.suite_profile):
            raise ValueError("批次输入需要实际文件")
        if destination.resolve() in {p.resolve() for p in (source,args.suite_profile) if p}:
            raise ValueError("报告目录不能覆盖证据输入")
        if str(destination).startswith(("\\\\","//")) or any(_link(p) for p in (destination,*destination.parents)):
            raise ValueError("请选择本地实际目录作为 --out")
        report_path = destination
        report = evaluate_workflow(source,args.suite_profile)
    except (ValueError,OSError) as exc:
        report = _fault("INVALID",str(exc),item="BATCH-INPUT")
    except Exception as exc:
        report = _fault("ERROR",f"批次检查器发生 {type(exc).__name__}",item="BATCH-INPUT")
    report["acceptance"] = local_acceptance(report)
    if report_path is not None:
        try:
            _persist_report(write_report, report_path, report, inputs=(source, args.suite_profile))
        except (OSError,ValueError) as exc:
            report = _fault("ERROR",f"无法写入批次报告。{exc}",item="BATCH-INPUT")
            report_path = None
    if args.json_output:
        print(json.dumps(report,ensure_ascii=False,allow_nan=False))
    else:
        print(terminal(report,args.explain))
        if report_path:
            print(f"报告  {report_path / 'index.html'}")
    return report["exit_code"]


def _check_science(args, project):
    from .study import local_acceptance
    from .check.report import terminal
    from .science.verify import evaluate_science, science_writer

    source = args.project.expanduser().absolute()
    destination = (args.out or (Path.cwd() / (source.stem + ".science-report"))).expanduser().absolute()
    report_path = None
    proof_file, proof_text = None, None
    try:
        if any((args.shot,args.run_globals,args.connection,args.suite_profile,args.only)):
            raise ValueError("科学案例使用独立 JSON。可用 --explain 展开报告中的核验项")
        if _link(source) or destination.resolve() == source.resolve():
            raise ValueError("请使用实际输入文件和独立报告目录")
        if str(destination).startswith(("\\\\","//")) or any(_link(p) for p in (destination,*destination.parents)):
            raise ValueError("请选择本地实际目录作为 --out")
        report_path = destination
        report, proof_file, proof_text = evaluate_science(source,project)
    except (ValueError,OSError) as exc:
        report = _fault("INVALID",str(exc),item="SCIENCE-INPUT")
    except Exception as exc:
        report = _fault("ERROR",f"科学检查器发生 {type(exc).__name__}",item="SCIENCE-INPUT")
    report["acceptance"] = local_acceptance(report)
    if report_path is not None:
        try:
            def writer(directory,payload):
                science_writer(directory,payload,proof_file,proof_text)
            _persist_report(writer, report_path, report, inputs=(source,))
        except (OSError,ValueError) as exc:
            report = _fault("ERROR",f"无法写入科学报告。{exc}",item="SCIENCE-INPUT")
            report_path = None
    if args.json_output:
        print(json.dumps(report,ensure_ascii=False,allow_nan=False))
    else:
        print(terminal(report,args.explain))
        if report_path:
            print(f"报告  {report_path / 'index.html'}")
    return report["exit_code"]


def main(argv=None):
    # Explicitly choose UTF-8 for redirected output on PowerShell and CI.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    args = _arguments(argv)
    if args.command == "check":
        study_path = args.project.expanduser().absolute() / "study.json"
        if os.path.lexists(study_path):
            return _check_study(args)
        if args.expect_sha256 is not None:
            from .check.report import terminal
            from .study import local_acceptance

            report = _fault("INVALID", "--expect-sha256 需要 study-v1 工程", item="SCOPE-001")
            report["acceptance"] = local_acceptance(report)
            print(json.dumps(report, ensure_ascii=False) if args.json_output else terminal(report))
            return 3
        if args.project.suffix.lower()==".json":
            try:
                project = read_json(args.project.expanduser().absolute())
            except (OSError,ValueError):
                project = None
            if isinstance(project,dict) and project.get("profile")=="science-v1":
                return _check_science(args,project)
            if isinstance(project,dict) and "profile" in project and project["profile"] != "batch-v1":
                from .check.report import terminal
                from .study import local_acceptance

                report = _fault("INVALID", "未知或不能直接检查的 JSON profile", item="PROJECT-001")
                report["acceptance"] = local_acceptance(report)
                print(json.dumps(report, ensure_ascii=False) if args.json_output else terminal(report))
                return 3
            return _check_batch(args)
        if args.project.suffix.lower()==".py" or any((args.shot,args.suite_profile,args.run_globals,
                                                      args.connection,args.out)):
            return _check_suite(args)
        return _check(args)
    try:
        return _formalize(args)
    except (ValueError, OSError) as exc:
        print(f"INVALID  {exc}", file=sys.stderr)
        return 3
