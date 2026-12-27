# An Explicit Height Bound for Integer Büchi Quintuples

**Zhaorui Wu · Version 2 · 27 December 2026**

[Read the paper (PDF, 61 pages)](paper/buchi.pdf) · [LaTeX source (ZIP)](paper/Buchi-v2-LaTeX.zip) · [Browse LaTeX](paper/buchi.tex)

[Browse the Lean proof](lean/) · [Lean source and build scripts (ZIP)](lean/Buchi-Lean-T3-216-2026-12-27-verified.zip) · [Reproduction guide](lean/REPRODUCE.md) · [Clean build and axiom audit](verification/lean-4.35.0.txt)

Every nontrivial integer Büchi quintuple has all five roots bounded in absolute value by an explicit tower of three powers of two. The height bound, effective finiteness and a sufficient length for triviality have been checked in Lean 4.35.0. **The bound does not show that the exceptional set is empty.** It is far too large for exhaustive search.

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

## What changed in V2

The height bound is unchanged. The paper now follows the formal proof, including the four-coordinate boundary test in §2, the finite-jet arguments in §§3–4 and weighted interpolation in §10.

- **Integer sequences.** The height bound makes the exceptional set effectively finite. Together with Hensley's infinite four-term family, this gives the exact threshold $M_f(\mathbb Z)=5$ for finiteness, not necessarily for the absence of exceptions.
- **Polynomial sequences.** Five consecutive inputs force triviality over $\mathbb Q[t]$ and $\mathbb Z[t]$ when at least one entry is nonconstant. Four do not suffice. The proof imposes no degree bound and does not use the integer height theorem or the external results of §1.3. The [boundary test](paper/s2.tex) in §2.5 uses the auxiliary estimate $H(P)<105$.
- **Weighted interpolation.** [Theorem 3](paper/s10.tex) bounds the number of distinct projection values even when the fibres have positive dimension. For two or more selected points, the extra degree allowance is $(d-1)t$, independent of the jet order. Here $d$ is the degree of the eliminant and $t$ bounds the weighted degree of the projection.

## What Lean checks

Start with the [expanded statements](lean/project11/Project11Audit.lean) to read the hypotheses without project-specific definitions. The [linked proofs](lean/project11/Project11Buchi.lean) use the arithmetic results from Project 11.

| Result | Theorem in `Buchi` | Expanded statement in `Buchi.Audit` |
| --- | --- | --- |
| Strict bound on every signed root | `integer_height` | `signed_height` |
| Exact finite set of nontrivial quintuples | `effective_finiteness` | `finite_exceptions` |
| Triviality at every length at least $2T_3(216)+1$ | `effective_length` | `length_bound` |

The [clean build record](verification/lean-4.35.0.txt) reports 2,698 Project 11 modules rebuilt from source with prepared Mathlib objects and no cached Project 11 modules. These six declarations and the 21 [appendix checks](lean/s12/XiaoCheck.lean) use only `propext`, `Classical.choice` and `Quot.sound`. This was a Lean build and axiom audit, not an independent kernel replay. The [earlier incremental build](lean/VERIFICATION.txt) is recorded separately.

The four-term sharpness argument, the polynomial theorem and the sharper degree allowance in Theorem 3 are paper proofs. The [Lean interpolation proof](lean/s10/FixedSelectors.lean) uses a uniform allowance without needing the sharper value.

## Reproduce the results

**Paper.** Run `pdflatex buchi.tex` three times in `paper/` or in the extracted LaTeX archive.

**Lean.** Follow [REPRODUCE.md](lean/REPRODUCE.md) to prepare [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [Project 11](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups) at the pinned revisions. The archive contains all local proof sources and compatibility patches, not the two upstream trees or precompiled objects. On Linux, from `lean/` or the extracted Lean archive, use absolute paths:

~~~sh
bash verify.sh /path/to/mathlib4 /path/to/project11/src 2
~~~

The last argument controls parallelism. The optional `--plan` mode inventories sources but does not check proofs.

## AI contribution disclosure

The mathematical proof presented in this paper was developed by OpenAI’s GPT Astra models through a coordinated multi-agent research process, including the discovery of the proof strategy, mathematical derivations, intermediate lemmas, and explicit constant calculations. Additional AI agents independently reviewed the arguments. AI agents also formalized and verified the main integer results in Lean. The human author defined the research objectives, provided strategic direction, determined which research avenues to prioritize, and coordinated the overall research process.

## Supplementary material

- [Appendix A: Xiao's public preprint, version 3](paper/xiao.tex) · [Earlier algebraic checks](05-xiao-public-v3-audit/README.md). These arguments are independent of the integer bound and do not address unpublished revisions.
- [A finite Euler-operator test for integrality](supplementary/euler-integrality.md). This standalone note is not part of the V2 paper.

## Earlier versions and research notes

[Version 1 on arXiv](https://arxiv.org/abs/2612.33538v1) · [V1 PDF](paper/Buchi-v1.pdf) · [V1 source and Python checks](paper/Buchi-v1-source.zip)

The [22-slot argument](07-global-bound-update/main.md), [dependencies](07-global-bound-update/README.md) and [review notes](07-global-bound-update/checks.md) document the earlier paper proof. For the current proof use V2 and the Lean sources above.

### Original six-level bound

The original argument below is retained separately:

$$
\boxed{\max_{0\le i\le 4}|Y_i| < T_6(10^{16}\cdot 5^5+1).}
$$

The inner argument is $31\,250\,000\,000\,000\,000\,001$. The six exponentiations are part of the bound; this number alone is not a search cutoff.

### How the original argument works

The difficulty is to bound points **on** the exceptional curves as well as those off them. An effective height inequality controls the complement. For each exceptional curve a projection gives an equation with controlled degree and coefficients. The remaining estimates depend on the geometry of the curve at infinity: effective Siegel handles the hyperbolic case, and an explicit Runge estimate handles the split rational two-puncture case. The boundary lemmas explain why the other low-complexity cases cannot produce nonconsecutive windows.

| Route | What to read | Conclusion |
| --- | --- | --- |
| Direct | [The surface argument](03-explicit-bound/v30.md), with [G7](02-boundary/G7-no-polynomial-windows.md) and [G8b](02-boundary/G8b-published-elliptic-obstruction.md) using [G8](02-boundary/G8-conjugate-boundary.md) | Six levels, inner argument $10^{16}\cdot13^5+1$ |
| Refined | [Four-term map](01-finiteness/v28.md), [four-line specialization](03-explicit-bound/v30a.md), then §§2–4 of the direct argument | Six levels, inner argument $10^{16}\cdot5^5+1$ |
| Qualitative | [Four-term finiteness argument](01-finiteness/v28.md) and the boundary lemmas | Finiteness without a numerical cutoff |

The refined route reuses the map and estimates from the qualitative note, not its unspecified height constant. The labels v28, v30 and v30a are retained to match the review records.

### Checks on the original notes

The [review notes](05-independent-checks/README.md) record checks by research agents, not journal peer review. The [external inputs](04-theorem-inputs/README.md) concern the earlier argument. No priority claim is made.

To replay the six algebraic and numerical checks from the repository root with Python 3.11 or later:

~~~sh
python -m pip install sympy==1.14.0
python 06-controls/verify.py --replay
~~~

The checks compare fixed computations with [recorded outputs](06-controls/REPLAY.md). They do not check every inference in the notes, evaluate the tower or enumerate all windows.
