"""Run the independent statement/counterexample checks on your own fresh rebuild."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from rebuild import ALLOWED, ROOT, digest, read_index, require

CHECKS = ("KernelEvenAux", "KernelEvenDomain", "KernelK10", "KernelLDL",
          "KernelPointControls", "KernelRound2", "KernelSpectral", "KernelTensorSpin")


def review(home, jobs):
    bundle = home / "round2"
    spec = read_index()
    lock = json.loads((bundle / "verified.json").read_text(encoding="utf8"))
    lean = Path(shutil.which("lean") or "lean").resolve(strict=True)
    require(digest(lean) == lock["lean_sha256"], "Lean executable changed")
    require(lock["sources"] == spec["sources"] and lock["upstream"] == spec["upstream"],
            "source set or dependency manifest changed")
    require({n[:-5] + ".olean" for n in spec["sources"]} == set(lock["objects"]), "objects missing")
    for name, expected in {**spec["sources"], **lock["objects"]}.items():
        require(digest(bundle / name) == expected, name)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(bundle)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ])

    def check(name):
        with tempfile.TemporaryDirectory() as folder:
            source = ROOT / "checks" / (name + ".lean")
            shutil.copyfile(source, Path(folder) / source.name)
            result = subprocess.run([lean, "-j2", source.name], env=env, cwd=folder,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (home / (name + ".log")).write_bytes(result.stdout)
            require(result.returncode == 0, f"see {name}.log")
            output = result.stdout.decode("utf8")
            groups = re.findall(r"'[^'\n]+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
            count = source.read_text(encoding="utf8").count("#print axioms ")
            require(count > 0 and len(groups) == count, name)
            for group in groups:
                require({x.strip() for x in group.split(",") if x.strip()} <= ALLOWED, name)
            print(name, count, "axiom checks", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check, CHECKS))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("home", type=Path)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    review(args.home.resolve(), args.jobs)
