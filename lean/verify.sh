#!/usr/bin/env bash
# Offline, source-only build. Inputs are read-only; outputs go to a new directory.
set -euo pipefail
plan=false
if [[ ${1:-} == --plan ]]; then
    plan=true
    shift
fi
if (( $# < 2 || $# > 3 )); then
    echo 'usage: bash verify.sh [--plan] PATH_TO_MATHLIB PATH_TO_PROJECT11_SRC [parallel_jobs]' >&2
    exit 2
fi
mathlib=$(realpath "$1")
original=$(realpath "$2")
jobs=${3:-2}
cd -- "$(dirname -- "$0")"
root=$PWD
test -f "$mathlib/.lake/build/lib/lean/Mathlib.olean"
test -f "$original/Statements/MordellPlaneCurvesProved.lean"
build=$(mktemp -d "${TMPDIR:-/tmp}/buchi-check.XXXXXXXX")
echo "Build directory: $build"
lean --version
libs=("$mathlib/.lake/build/lib/lean" "$mathlib"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$(IFS=:; echo "${libs[*]}")"
export LEAN_NUM_THREADS=1
cd "$root/project11"
python3 flatten.py --out "$build/flat" Project11Audit XiaoCheck
cp -a "$original" "$build/src"
git -C "$build/src" apply "$root/s4/Canon2-4.35.patch" \
    "$root/s11/AdjoinRootMaximalIdeal-4.35.patch" "$root/s11/Isomorphic-4.35.patch" \
    "$root/s11/Const-4.35.patch" "$PWD/EtaleCoordinates-4.35.patch" \
    "$PWD/Coord-4.35.patch" "$PWD/Proofs-4.35.patch" "$PWD/HaCastNeZeroEq-4.35.patch"
if $plan; then
    python3 link11.py "$build/src" "$build/proofs"
    echo "Inventory only: no proofs checked."
    exit 0
fi
python3 -u link11.py "$build/src" "$build/proofs" --proofs -j "$jobs"
python3 -u stage11.py "$build/src" "$build/proofs" "$build/flat" "$build/local" \
    Project11Audit XiaoCheck --build --check-imports -j "$jobs"
