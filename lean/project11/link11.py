"""Inspect the pinned Project 11 proof closure and optionally compile clean sources.

No network access. With no mode flag, only report counts. --probe builds
the small dependency set needed for checking the PrimeBudget implication.
--proofs opts in to compiling the two *actual* official proof targets.
Keep this cache separate from the Project 06 tree and the flat scratch.
"""
from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from functools import lru_cache
from time import monotonic
import resource
import re
import subprocess
import os
import tempfile

HERE = Path(__file__).resolve().parent
IMPORT = re.compile(r'^(?:public )?import[ \t]+(?:all[ \t]+)?([\w.]+)', re.M)
ABC = 'P.AbcPolynomialMethod.'
GOALS = ['Statements.AbcInequalityRationalsProved', 'Statements.MordellPlaneCurvesProved']
PROBE = [ABC + 'DerivativeIdealElimination.GrpOver', ABC + 'WittCoordinatePolynomials.DepRestrictSupport']
parser = ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path, help='Project 11 src/ in the pinned tree')
parser.add_argument('cache', type=Path, help='Project 11-only output directory')
parser.add_argument('-j', '--jobs', type=int, default=1)
modes = parser.add_mutually_exclusive_group()
modes.add_argument('--probe', action='store_true')
modes.add_argument('--proofs', action='store_true')
args = parser.parse_args()
src, out = args.source.resolve(), args.cache.resolve()
if src == out:
    raise SystemExit('use an isolated cache outside the source directory')
names = {'.'.join(p.relative_to(src).with_suffix('').parts): p for p in src.rglob('*.lean')}
order, lines, imports = [], {}, {}

@lru_cache(None)
def visit(name):
    if name not in names:
        if name.split('.')[0] not in {'Lean','Std','Mathlib','Init'}:
            raise ValueError('missing module: ' + name)
        return 0
    text = names[name].read_text(encoding='utf-8-sig')
    imports[name] = IMPORT.findall(text)
    depth = 1 + max(map(visit, imports[name]), default=0)
    order.append(name)
    lines[name] = len(text.splitlines())
    return depth

def obj(n):
    return out / (n.replace('.', '/') + '.olean')

depth = max(map(visit, PROBE if args.probe else GOALS))
print('Modules:', len(order), 'lines:', sum(lines.values()), 'max depth:', depth,
      'cached:',sum(obj(n).exists() for n in order), flush=True)
if not (args.probe or args.proofs):
    raise SystemExit
env = dict(os.environ)
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = os.pathsep.join([str(out)] + [p for p in env.get('LEAN_PATH', '').split(os.pathsep) if p])
opts = ['lean', '-j1', '-DmaxHeartbeats=3200000', '-DsynthInstance.maxHeartbeats=300000']
strict = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3']
start = monotonic()
blocked, failed = set(), set()
def compile_one(i, n):
    target = obj(n)
    if target.exists() and target.stat().st_mtime_ns >= max(
        [names[n].stat().st_mtime_ns] +
        [obj(k).stat().st_mtime_ns for k in imports[n] if k in names]):
        return True
    target.parent.mkdir(parents=True, exist_ok=True)
    path = names[n].relative_to(src)
    print(f'[{i}/{len(order)}] {n}', flush=True)
    # The release lakefile uses Lean defaults for Q, unlike P and Statements.
    flags = [] if n.startswith('Q.') else strict
    with tempfile.TemporaryDirectory(dir=out, prefix='.lean.') as tmp:
        temp = Path(tmp) / target.name
        run = subprocess.run(opts + flags + ['-o', str(temp), str(path)], cwd=src, env=env,
                             capture_output=True, text=True)
        if run.returncode:
            print(f'FAILED {n} (exit {run.returncode})\n' + run.stdout + run.stderr, flush=True)
            return False
        for sidecar in Path(tmp).iterdir():
            if sidecar != temp:
                sidecar.replace(target.parent / sidecar.name)
        temp.replace(target)
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f'{monotonic()-start:.1f}s elapsed {r.ru_utime+r.ru_stime:.1f}s CPU peak {r.ru_maxrss/1024:.0f} MiB', flush=True)
    return True

graph = TopologicalSorter({n: [m for m in imports[n] if m in names] for n in order})
graph.prepare()
positions = dict(zip(order, range(1, len(order)+1)))
pending = {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while graph.is_active():
        for n in graph.get_ready():
            if any(x in blocked or x in failed for x in imports[n]):
                blocked.add(n)
                graph.done(n)
            else:
                pending[pool.submit(compile_one, positions[n], n)] = n
        if pending:
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for f in done:
                n = pending.pop(f)
                if not f.result():
                    failed.add(n)
                graph.done(n)

print(f'Finished: {len(order)-len(failed)-len(blocked)} ready, {len(failed)} failures, '
      f'{len(blocked)} blocked dependents.', flush=True)
if failed:
    raise SystemExit(1)
if args.proofs:
    subprocess.run(['lean', '-j1', '-o', str(obj('Project11Linked')), 'Project11Linked.lean'],
                   cwd=HERE, env=env, check=True)
