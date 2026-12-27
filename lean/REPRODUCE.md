# Integer Büchi quintuples · Lean 4.35.0

The main assertion is the strict bound on *each* absolute value of five
signed integer roots, for three second differences of two, unless their
squares are consecutive squares. The bound is 2^(2^(2^216)). This is not
a proof that the exceptional set is empty.

Start with [the expanded statements](project11/Project11Audit.lean), then
[the linked proof](project11/Project11Buchi.lean). The latter applies
[BuchiReduction](s2/BuchiReduction.lean) to the actual arithmetic proofs through
[Project11Prime](project11/Project11Prime.lean) and
[Project11Linked](project11/Project11Linked.lean). The finite set in
[Consequences](s5/Consequences.lean) is defined by a bounded search; do
not try to print its elements. The separate [Xiao check](s12/XiaoCheck.lean)
concerns the displayed algebra of the cited v3 preprint only. It has no
role in proving the height bound.

## Inputs

Use Linux, Bash, Git, Python 3.10 or newer, and Lean 4.35.0 on PATH
(release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
Prepare these two external dependencies first. Neither the upstream trees
nor any precompiled proof objects are shipped in this archive.

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
  at 56a005855ea17e0b0958f73ec801ae140b0a1679, including its pinned
  dependencies. Run `lake exe cache get` in that checkout, or build it.
- [Alpöge–Anonymous–Claude Project 11](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups)
  at 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14. The project subtree
  is c59dd96eff422c720546b70d35812fba382bbbe2. Use its **src** directory
  unmodified. The [upstream verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/)
  used Lean 4.34.1; this project checks a source port to 4.35.0, not those
  binaries. Project 06 is not needed.

## Build

From the extracted root, with both paths absolute:

```sh
mathlib=/path/to/mathlib4
src=/path/to/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/src
bash verify.sh --plan "$mathlib" "$src"
bash verify.sh "$mathlib" "$src" 2
```

The plan only checks source staging, patch application and inventory.
The second invocation is a substantial full build (the last argument is
the number of parallel Lean processes). Use a filesystem with sufficient
free space for the build under TMPDIR. Both commands print their own new
build directory and leave it in place. No existing tree is edited. The
script sets LEAN_PATH from Mathlib, applies eight included compatibility
patches to a copy of the official sources, builds the 2,698 required
upstream modules, then compiles the chapter imports and checks the targets
together. No downloaded chapter objects or user-specific paths are used.

Check for a successful exit, the final import check, and the output of
`#print axioms` for the three theorems in each of the following namespaces:

- `Buchi`: integer_height, effective_finiteness, effective_length.
- `Buchi.Audit`: signed_height, finite_exceptions, length_bound.

Only propext, Classical.choice and Quot.sound should occur. A plan, an
intermediate conditional theorem, or a partial build is not this check.
The appendix has its own 21 axiom queries. The formal argument uses
alternative proofs in several places: in particular the Runge construction
in §2 and the finite-jet resultant argument in §§3–4. Checking the final
statements does not certify every line of the informal manuscript.
