# External results and verification boundary

The links below distinguish the **statements** used here from the published checks of their proofs. The challenge files may end with placeholders; they are not the proof implementations.

## Explicit bounds

The [independent verification report for project 06](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/) identifies the source tree, toolchain, statement comparisons and kernel replays. The project tree used in that report is `8f75ef2b2a963aa16e3e219455b499b09801ba9b`.

- [VojtaConjecture.Statement](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/logs/VojtaConjecture.lean): see the definitions of bounded polynomial, atlas, modulus, exceptional set and explicit inequality, especially lines 21–27, 201–220 and 271–317. These are the conditions to check in the direct and four-line arguments.
- [EffectiveMordellSharp.AllDegrees](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/logs/EffectiveMordellSharp.lean): the Siegel conjunct, lines 81–107, supplies the bound for integral points when $2g+n>2$. No appeal to the separate Special statement is required.
- P. Habegger, [Quasi-equivalence of heights and Runge's theorem](https://www.math.purdue.edu/~eremenko/Pdf/habegger.pdf), Theorem 2: the split two-puncture case.

## Qualitative route and geometry

- [SharpHigherABC statement](https://math.mit.edu/~drew/abc/logs/SharpHigherABC.lean) and [verification report](https://math.mit.edu/~drew/abc/): the qualitative four-term argument uses the specialization in §A of [v28](../01-finiteness/v28.md).
- M. Artebani, A. Laface and D. Testa, [On Büchi's K3 surface](https://arxiv.org/abs/1212.1426), Proposition 4.2: invariant divisor classes.
- E. González-Jiménez and X. Xarles, [Five squares in arithmetic progression over quadratic fields](https://ems.press/content/serial-article-files/38451), Corollary 2.2 and Lemmas 3.1–3.2 and 6.1: the quadratic progression and elliptic image in G8b.

The geometric reductions, estimates of constants and application of these inputs are the responsibility of these notes. The linked checks do not certify those steps.
