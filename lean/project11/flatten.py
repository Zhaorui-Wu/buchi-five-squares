"""Collect the chapter sources needed by stage11.py. No network or build.
    python3 flatten.py                     # inventory only
    python3 flatten.py --out /new/flat     # write into a fresh directory
    python3 flatten.py --check /old/flat   # verify the staged chapter sources
The two wrappers and the Project11* bridges remain beside stage11.py.
"""
from argparse import ArgumentParser
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil
from zipfile import ZIP_DEFLATED, ZipFile

here = Path(__file__).resolve().parent
root = here.parent
parser = ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--out", type=Path)
mode.add_argument("--check", type=Path)
mode.add_argument("--archive", type=Path, help="package both the expanded theorem and the appendix")
parser.add_argument("targets", nargs="*", default=["Project11Buchi"])
args = parser.parse_args()
if args.archive:
    args.targets = ["Project11Audit", "XiaoCheck"]
imports = re.compile(r"^(?:public )?import[ \t]+(?:all[ \t]+)?([\w.]+)", re.M)
external = {"P", "Q", "Statements", "Lean", "Mathlib", "Init", "Std"}
sources = {}
for src in [*root.glob("s[0-9]*/*.lean"), *here.glob("*.lean"), root/"BuchiCheck.lean"]:
    if src.stem in sources:
        parser.error(f"duplicate module {src.stem}: {sources[src.stem]} and {src}")
    sources[src.stem] = src
graph = {}
pending = list(args.targets)
while pending:
    name = pending.pop()
    if name in graph:
        continue
    if name not in sources:
        parser.error(f"missing local module {name}")
    deps = [d for d in imports.findall(sources[name].read_text(encoding="utf-8-sig"))
            if d.partition(".")[0] not in external]
    graph[name] = deps
    pending.extend(deps)

order = list(TopologicalSorter(graph).static_order())
files = [sources[n] for n in order if sources[n].parent != here]
print("Chapter files:", len(files), "bridge files:", len(order) - len(files))
print(dict(sorted(Counter(s.parent.name for s in files).items())))
if args.out:
    args.out.mkdir(parents=True, exist_ok=False)
    for s in files:
        shutil.copyfile(s, args.out / s.name)
if args.check:
    def normal(s):
        return s.read_bytes().replace(b"\r\n", b"\n")

    wrong = [s.name for s in files if not (args.check/s.name).is_file()
             or normal(args.check/s.name) != normal(s)]
    if wrong:
        parser.error("missing or different: " + ", ".join(wrong))
    print("All required chapter sources match (line endings ignored).")
if args.archive:
    extras = [root / f for f in ("lean-toolchain", "verify.sh", "REPRODUCE.md", "VERIFICATION.txt",
                                "s12/README.md")]
    extras += [here / f for f in ("link11.py", "stage11.py", "flatten.py")]
    for d in (root / "s4", root / "s11", here):
        extras.extend(d.glob("*-4.35.patch"))
    entries = [sources[n] for n in order] + extras
    for src in entries:
        if not src.is_file():
            parser.error(f"missing source {src}")
    with ZipFile(args.archive, "x", compression=ZIP_DEFLATED) as archive:
        for src in sorted(entries):
            archive.write(src, src.relative_to(root).as_posix())
    print("Source archive:", args.archive, "entries:", len(entries))
