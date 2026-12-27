# An explicit height bound for integer Büchi quintuples

**Zhaorui Wu · Research notes · 20 December 2026**

**Manuscript:** [Read the paper (PDF)](paper/buchi.pdf) · [Download the LaTeX source and checks](paper/Buchi-v1-source.zip) · [Browse the source](paper/buchi.tex)

The integrated manuscript presents the 22-slot proof of the bound $T_3(216)$. The appendix on Xiao's preprint is independent of the proof. To rebuild, run `pdflatex buchi.tex` three times from `paper/`. Run `python budget.py` for the numerical bounds and `python minors.py` for the appendix calculations (requires SymPy).

These notes give an explicit upper bound for the size of a possible counterexample to the five-square problem over the integers. The bound is finite but far too large to search. **The notes do not prove that there are no counterexamples.**

## Statement

Let $Y_0,\ldots,Y_4$ be arbitrary integers satisfying

$$
Y_{i+2}^2-2Y_{i+1}^2+Y_i^2=2 \qquad (i=0,1,2).
$$

Call the window *consecutive* if there is an $a\in\mathbb Z$ such that $Y_i^2=(a+i)^2$ for every $i$. This convention allows arbitrary signs and reversal. There is no monotonicity, distinctness or extendibility hypothesis.

Define $T_0(n)=n$ and $T_{j+1}(n)=2^{T_j(n)}$. **Theorem (global height bound).** Every nonconsecutive integer window as above satisfies

$$
\boxed{H=\max_{0\le i\le4}|Y_i| < T_3(216) = 2^{2^{2^{216}}}.}
$$

Read the [22-slot argument](07-global-bound-update/main.md), [proof dependencies and replay instructions](07-global-bound-update/README.md), and [checks and scope](07-global-bound-update/checks.md). This is a paper argument on stated inputs, not an end-to-end formal verification. The estimate applies to the roots, not their squares. It is still far beyond exhaustive search.

## Original six-level bound

The original argument below is retained separately:

$$
\boxed{\max_{0\le i\le 4}|Y_i| < T_6(10^{16}\cdot 5^5+1).}
$$

The inner argument is $31\,250\,000\,000\,000\,000\,001$. The six exponentiations are part of the bound; this number alone is not a search cutoff.

## How the original argument works

The difficulty is to bound points **on** the exceptional curves as well as those off them. An effective height inequality controls the complement. For each exceptional curve a projection gives an equation with controlled degree and coefficients. The remaining estimates depend on the geometry of the curve at infinity: effective Siegel handles the hyperbolic case, and an explicit Runge estimate handles the split rational two-puncture case. The boundary lemmas explain why the other low-complexity cases cannot produce nonconsecutive windows.

| Route | What to read | Conclusion |
| --- | --- | --- |
| Direct | [The surface argument](03-explicit-bound/v30.md), with [G7](02-boundary/G7-no-polynomial-windows.md) and [G8b](02-boundary/G8b-published-elliptic-obstruction.md) using [G8](02-boundary/G8-conjugate-boundary.md) | Six levels, inner argument $10^{16}\cdot13^5+1$ |
| Refined | [Four-term map](01-finiteness/v28.md), [four-line specialization](03-explicit-bound/v30a.md), then §§2–4 of the direct argument | Six levels, inner argument $10^{16}\cdot5^5+1$ |
| Qualitative | [Four-term finiteness argument](01-finiteness/v28.md) and the boundary lemmas | Finiteness without a numerical cutoff |

The refined route reuses the map and estimates from the qualitative note, not its unspecified height constant. The labels v28, v30 and v30a are retained to match the review records.

## Verification and scope

This is an AI-assisted research project. The [review notes](05-independent-checks/README.md) record separate checks by research agents, not journal peer review. The [external inputs](04-theorem-inputs/README.md) include independently kernel-checked Lean theorems. **The application to five squares is a mathematical argument on paper, not an end-to-end Lean proof.** No priority claim is made.

To replay the six algebraic and numerical checks from the repository root with Python 3.11 or later:

~~~sh
python -m pip install sympy==1.14.0
python 06-controls/verify.py --replay
~~~

The checks compare fixed computations with [recorded outputs](06-controls/REPLAY.md). They do not check every inference in the notes, evaluate the tower or enumerate all windows.

## Separate appendix

[On the public v3 of Xiao's preprint](05-xiao-public-v3-audit/README.md) examines a matrix argument using exact computations. Neither the height bound nor the finiteness argument depends on this appendix. The computations do not address unpublished revisions.

## Supplementary material

[A finite Euler-operator test for integrality](supplementary/euler-integrality.md) gives a linear criterion and proof for an entire fibre without expanding individual branches. It is independent of the height bound.
