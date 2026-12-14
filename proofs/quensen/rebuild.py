"""Rebuild the reviewed source set in a fresh directory. Never install a pin."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
INDEX = ROOT.parents[1] / 'src/lab/science/resources/quensen-index.json'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def read_index():
    spec = json.loads(INDEX.read_text(encoding='utf-8'))
    require(digest(ROOT / 'lake-manifest.json') == spec['upstream'], 'dependency manifest changed')
    sources = {p.name: digest(p) for p in (ROOT / 'src').glob('*.lean')}
    require(sources == spec['sources'], 'reviewed Lean sources do not match the release')
    require(all(set(v) <= ALLOWED for v in spec['axioms'].values()), 'unexpected axiom in index')
    return spec


def rebuild(home, jobs):
    spec = read_index()
    lean = Path(shutil.which('lean') or 'lean').resolve(strict=True)
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require(version.startswith('Lean (version 4.36.0,'), version)
    initial = digest(lean)
    bundle = home / 'round2'
    bundle.mkdir(parents=True, exist_ok=False)
    modules = [f[:-5] for f in spec['sources']]
    env = os.environ.copy()
    external = [str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join([str(bundle), *external])
    deps = {}
    for file, expected in spec['sources'].items():
        path = bundle / file
        shutil.copyfile(ROOT / 'src' / file, path)
        require(digest(path) == expected, file)
        imports = re.findall(r'^(?:public\s+)?import\s+(\S+)', path.read_text(encoding='utf8'), re.M)
        deps[path.stem] = set(imports).intersection(modules)
    done, active = set(), {}

    def run(name, build=True):
        args = [lean, '-j2', *(['-o', name + '.olean'] if build else []), name + '.lean']
        log = bundle / (name + '.log')
        with log.open('wb') as out:
            rc = subprocess.run(args, env=env, cwd=bundle, stdout=out, stderr=subprocess.STDOUT).returncode
        print(name, rc, flush=True)
        require(rc == 0, f'See {log}')

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(modules):
            for name in modules:
                if len(active) >= jobs:
                    break
                if name not in done and name not in active.values() and deps[name] <= done:
                    active[pool.submit(run, name)] = name
            require(active, 'cyclic module graph')
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(active.pop(future))

    audit = ''.join(f'import {m}\n' for m in modules)
    audit += ''.join(f'#check {n}\n#print axioms {n}\n' for n in spec['axioms'])
    (bundle / 'Review.lean').write_bytes(audit.encode())
    run('Review', False)
    report = bundle / 'Review.log'
    pattern = r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
    matches = re.findall(pattern, report.read_text(encoding='utf-8'), re.M)
    axioms = {n: sorted(x.strip() for x in group.split(',') if x.strip()) for n, group in matches}
    require(len(matches) == len(axioms) and axioms == {n: sorted(v) for n, v in spec['axioms'].items()},
            'transitive axiom report differs from the release')
    require(initial == digest(lean) and read_index() == spec, 'inputs changed during build')
    require(all(digest(bundle / f) == h for f, h in spec['sources'].items()), 'staged source drift')
    lock = dict(spec, version=version, lean_sha256=initial, status='kernel_checked', check_exit=0,
                modules=len(modules), declarations=len(axioms), axiom_report=digest(report),
                axioms=axioms, objects={m+'.olean': digest(bundle / (m+'.olean')) for m in modules})
    dest = bundle / 'verified.json'
    with dest.open('xb') as out:
        out.write((json.dumps(lock, indent=2, ensure_ascii=False) + '\n').encode())
    print(version, lean)
    print(len(modules), 'modules,', len(axioms), 'declarations, SHA-256', digest(dest))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('home', type=Path, help='new verifier-owned proof directory')
    parser.add_argument('--jobs', type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    rebuild(args.home.resolve(), args.jobs)
