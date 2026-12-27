"""Stage local chapters against Project 11 without modifying either input tree.
Default: inventory only. --build: one pass, no waiting or upstream builds.
LEAN_PATH on entry must contain only the matching Mathlib and its dependencies.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from filecmp import cmp
from functools import lru_cache
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

here = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument('src', type=Path, help='Project 11 working source')
parser.add_argument('cache', type=Path, help='Project 11 --proofs output (read only)')
parser.add_argument('flat', type=Path, help='matching Lean 4.35 chapter scratch (read only)')
parser.add_argument('out', type=Path, help='separate directory for unified local chapters')
parser.add_argument('targets', nargs='*', default=['Project11Buchi'])
parser.add_argument('--build', action='store_true', help='build ready local modules only')
parser.add_argument('-j','--jobs', type=int, default=1, help='concurrent lean processes')
parser.add_argument('--limit', type=int, help='cap local compilations in this run')
parser.add_argument('--check-imports', action='store_true', help='after --build import the requested targets together')
parser.add_argument('--statements', type=Path, help='optional prebuilt Statements/ parent')
args = parser.parse_args()
if args.jobs < 1:
    parser.error('jobs must be positive')
src, cache, flat, out = [x.resolve() for x in (args.src, args.cache, args.flat, args.out)]
if out in {src, cache, here, flat} or out.is_relative_to(cache) or out.is_relative_to(src):
    parser.error('give the separate local output directory, not an input tree')
imports = re.compile(r'^(?:public )?import[ \t]+(?:all[ \t]+)?([\w.]+)', re.M)
wrappers = {'MordellPlaneCurves','AbcInequalityRationals'}
official = {'P','Q','Statements'}
inputs, builds, counts, unavailable = {}, [], Counter(), set()
parts = ('.olean.private','.olean.server','.ir','.ir.sig','.olean')

def identical(a, b):
    for suffix in parts:
        x, y = a.with_suffix(suffix), b.with_suffix(suffix)
        if x.is_file() != y.is_file() or x.is_file() and not cmp(x,y,shallow=False):
            return False
    return True

# A path denotes a verified available dependency. None denotes an upstream
# wait; False denotes a local dependency scheduled for a rebuild.
def current(binary, source, deps):
    return binary.is_file() and binary.stat().st_mtime_ns >= max(
        [source.stat().st_mtime_ns] + [p.stat().st_mtime_ns for p in deps])

@lru_cache(None)
def stage(n):
    prefix = n.split('.')[0]
    is_mit = prefix in official
    rel = Path(n.replace('.', '/'))
    root = src if is_mit else here if n in wrappers or n.startswith('Project11') else flat
    s = root / rel.with_suffix('.lean')
    body = s.read_bytes()
    oldsrc = flat / rel.with_suffix('.lean')
    oldobj = oldsrc.with_suffix('.olean')
    obj = rel.with_suffix('.olean')
    bench = cache / obj
    same_src = root == flat or (oldsrc.is_file() and oldsrc.read_bytes() == body)
    aux = None
    if args.statements and n in {'Statements.' + k for k in wrappers}:
        candidate = args.statements.resolve() / obj
        if (candidate.is_file() and candidate.with_suffix('.lean').read_bytes() == body
                and current(candidate, candidate.with_suffix('.lean'), [])):
            aux = candidate
    # The full builder publishes objects atomically. Do not try to build
    # missing MIT modules; only follow a legacy branch if it matches exactly.
    if is_mit and not bench.is_file() and not same_src:
        if aux:
            inputs[obj] = aux
            counts['statement cache'] += 1
            return aux, False
        unavailable.add(n)
        return None, False
    names = [x for x in imports.findall(body.decode('utf-8-sig'))
             if x.split('.')[0] not in {'Init','Mathlib','Lean','Std'}]
    deps = [stage(x) for x in names]
    olddeps = [flat / (x.replace('.', '/') + '.olean') for x in names]
    old_ok = same_src and all(k for _,k in deps) and current(oldobj,oldsrc,olddeps)
    if (is_mit or n == 'Project11Linked') and all(p for p,_ in deps) and current(
            bench,s,[p for p,_ in deps]):
        inputs[obj] = bench
        counts['P11 cache'] += 1
        # The official binary is always the import. When it merely supersedes
        # a bit-identical earlier build, keep the earlier freshness timestamp.
        if old_ok and identical(bench,oldobj):
            return oldobj, True
        if aux and identical(bench,aux):
            return aux, False
        return bench, False
    if old_ok:
        inputs[obj] = oldobj
        counts['matched MIT'] += int(is_mit)
        counts['unchanged local'] += int(not is_mit)
        return oldobj, True
    if is_mit:
        unavailable.add(n)
        return None, False
    if any(p is None for p,_ in deps):
        counts['local waiting'] += 1
        return None, False
    rebuilt = out / obj
    if all(p for p,_ in deps):
        checked = [p for p,_ in deps]
        if current(rebuilt, s, checked):
            counts['unified cache'] += 1
            return rebuilt, False
        # A restored source may be newer than its unified object. Only accept
        # it when a fresh flat build of the current source matches every
        # unified object part, and every unified dependency is still current.
        # Preserve the original unified timestamp and never import flat here.
        if (same_src and current(rebuilt, rebuilt, checked)
                and current(oldobj, oldsrc, olddeps) and identical(rebuilt, oldobj)):
            counts['restored source, identical object'] += 1
            return rebuilt, False
    builds.append((n,root,s,rebuilt,names))
    return False, False

for n in args.targets:
    stage(n)
print('Inventory:', dict(counts), 'ready to build:',len(builds), flush=True)
if unavailable:
    print('Waiting on Project 11:',', '.join(sorted(unavailable)),flush=True)
if not args.build:
    raise SystemExit
out.mkdir(parents=True,exist_ok=True)
# The overlay is per pass. Never put flat, the old Statements copies, or a
# partially populated upstream package prefix directly on LEAN_PATH.
with TemporaryDirectory(prefix='overlay.', dir=out) as tmp:
    for rel, source in inputs.items():
        dst = Path(tmp) / rel
        dst.parent.mkdir(parents=True,exist_ok=True)
        for suffix in parts:
            obj = source.with_suffix(suffix)
            if obj.is_file():
                dst.with_suffix(suffix).symlink_to(obj)
    env = dict(os.environ)
    env['LEAN_NUM_THREADS']='1'
    env['LEAN_PATH']=os.pathsep.join([tmp,str(out)]+[p for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    def compile_one(n, root, s, target):
        target.parent.mkdir(parents=True,exist_ok=True)
        with TemporaryDirectory(dir=out,prefix='compile.') as stage_dir:
            result = Path(stage_dir)/target.name
            subprocess.run(['lean','-j1','-DmaxHeartbeats=3200000','-R',str(root),'-o',str(result),str(s)],
                           env=env,cwd=out,check=True)
            for sidecar in Path(stage_dir).iterdir():
                if sidecar != result:
                    sidecar.replace(target.parent / sidecar.name)
            result.replace(target)
    todo = {n:(root,s,target,names) for n,root,s,target,names in builds[:args.limit]}
    graph = {n: [x for x in names if x in todo] for n,(_,_,_,names) in todo.items()}
    order = TopologicalSorter(graph)
    order.prepare()
    futures, ready, failures, i = {}, [], set(), 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while order.is_active():
            ready.extend(reversed(order.get_ready()))
            while ready and len(futures) < args.jobs:
                n = ready.pop()
                if failures.intersection(graph[n]):
                    failures.add(n)
                    order.done(n)
                    continue
                i += 1
                print(f'{i}/{len(builds)}: {n}',flush=True)
                futures[pool.submit(compile_one,n,*todo[n][:3])] = n
            if futures:
                for f in wait(futures,return_when=FIRST_COMPLETED).done:
                    n = futures.pop(f)
                    try:
                        f.result()
                    except subprocess.CalledProcessError as exc:
                        failures.add(n)
                        print('FAILED', n, exc.returncode, flush=True)
                    order.done(n)
    if failures:
        print('Failed or blocked:',len(failures),flush=True)
        raise SystemExit(1)
    if args.check_imports and not unavailable and len(builds[:args.limit]) == len(builds):
        text = ''.join(f'import {n}\n' for n in args.targets)
        subprocess.run(['lean','-j1','--stdin'],input=text,text=True,env=env,cwd=out,check=True)
if unavailable or (args.limit is not None and args.limit < len(builds)):
    print('Partial pass only; requested targets are not all built.',flush=True)
    raise SystemExit(2)
print('All requested targets ready:',', '.join(args.targets))
