# Two-step transfer from Witt derivatives to the AAC integer vanishing criterion

This is a paper interface lemma. It assumes a proved instance of the stated criterion at the given parameters. It replaces the digit, probe and helper constructions in the finite transfer. No formal verification of this specialization is claimed.

## Source and dictionary

Use the AAC06 source under [P/AbcPolynomialMethod](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod). SHA-256 of the three files below matched the [MIT manifest](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/logs/src.sha256).

* [WittCoordinatePolynomials/DepRestrictSupport.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/WittCoordinatePolynomials/DepRestrictSupport.lean#L26-L89), 2dcfe76ef6a8d27232506150c9fed9901a86f12aa59a6388cc4bab21a25f2f9b.
* [DerivativeIdealElimination/GrpOver.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/GrpOver.lean#L18), 2692b85e7b7c6d3750c3c27b27c64d5f16032fce8a812b9611e3be6fe074c883.
* [SubspaceAuxiliaryPolynomial/RulesDep.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean#L97-L120), 382d57c2f6c66372736186f8a96d967cd75048da2334d5a8a4c64532788e61fd.

Use Witt length $n$, recursion depth **two**, and $P=p^{n-1}$. Over the algebraic closure of $\mathbb F_p$, idealMvPowerSeries is the polynomial ring in slots $Z_{lj}$, $0\le j<n$, with slot weights $p^j$. The function natDegreeBound divides by $P$, so submoduleDep $\tau,\gamma$ means every monomial satisfies $\sum_{lj}\tau_l p^j I_{lj}\le\gamma P$. Denote the space with $\tau=1,\gamma=k$ by $D_k$. The index submoduleDep_3 with parameters $1,1$ means weight **at least** $P$. Write $r_i=\rho_i(Z)$ using Witt operations. Then submoduleInProof_15 is the span $A_r$ of products of slots of $r_i$ indexed by discrepancy monomials of weight in $[P,kP]$. In particular $r_{i0}^P\in A_r$. The scalar polynomial grpOver of an integral polynomial $u$ reduced modulo $p$ is $u(Z_0^P)$, using ordinary arithmetic. Truncation to length $n$ does not affect any slot used here. Evaluation ev at wittVector_2 uses the integer homomorphism into Witt vectors, so base slots reduce modulo $p$.

Writing $N_0=0$, null at step $j+1$ includes every polynomial $F\in D_k$ of $\tau$-weight at most $\gamma_jP$ satisfying, for every factor $f$ separately,
$$F\in\big(\langle U_{jf}\rangle+A_r+N_j\big)D_k,\qquad U_{jf}=u_{jf}(Z_0^P)^{g_{jf}}.$$
Products are linear spans of products. Each $N_{j+1}$ includes $N_j$. Merely requiring jets to vanish at listed points would not justify this membership.


## First step for the shared coordinates in main.md

For clarity $R$ here bounds the degree of the eliminated ordinary polynomial. Use $b$ and $D_d$ of the main argument, and $\gamma_0=(D_d-1)h/J$. The discrepancy coordinates are the twenty mark equations and the shared lattice equations. The first step uses the products of the two factors in each of the ten pairs.

At the first step $f_\alpha\in N_1$. Indeed fix one pair and expand with independent $G_i,Q_i,\Delta_i$. Inversion of the two affine forms is legal in the Witt ring for $p>4$, and has coordinate degree at most one. Substitution has degree factor at most three, so every term has total weight at most $3RP$. Substitute back $G_i=d_{\nu i}$, $Q_i=q_{\nu i}$, $\Delta_i=r_{\nu i}$ as formal Witt polynomials. Terms of discrepancy weight $<P$ have the required factor $u_\nu(Z_0^P)^b$ and a multiplier of weight at most $9RP\le kP$. For every other term the discrepancy monomial itself maps into $A_r$ since its weight before substitution is in $[P,kP]$, and its remaining coefficient has weight at most $3RP$. These are polynomial identities. Both degree constraints hold by hypothesis. This proves the first step separately for every factor.

Here $2A<R$, the input degree is at most $2AP$ and $9R<k$. Before substitution back the discrepancy terms of weight at least $P$ are monomials in the two discrepancies alone with polynomial coefficients in the remaining variables. This is exactly the use of $A_r$ required by the criterion. For the second step see the shared moment construction in **main.md**, §5.
