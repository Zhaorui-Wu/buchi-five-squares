# Checks on the 22-slot deduction

This note records checks of the changed argument, not a new proof of the outside theorems or an end-to-end formal certificate. The review covers the all-genus height reduction, the generic lift, and the deformation and contraction arguments used in [the manuscript](main.md). It takes the cited external theorems as inputs. The review was AI-assisted and is neither journal peer review nor a Lean verification.

### The integer point and the shift

The earlier height *conclusion* cannot be used at the lower cutoff. Instead apply the projection estimate with input degree $8M$, substituted degree $m=16M$ and plane degree $16m=256M$. In the Sylvester estimate at most eight rows involve the new relation. The coefficient-log bound is therefore at most

$$m^3+8B_s^4(1+4ch).$$

Indeed the other terms are bounded by $201m^2+324m\log m+24m<m^3$. Under the slope bound in the height synthesis the term proportional to $h$ contributes at most $h/128$; the four separate guards in §1 control the remainder. In particular this exclusion already rules out $T=4$ by the relation $X-4$. No second prime is needed for that special case. Now $H^2-4Y_1^2=12-3T$ is nonzero, hence has absolute value at least $H$. This suffices for the lower bound on $T$ even without a quadratic estimate.

For the interpolation, each shift contributes $8M+1$ rows but also $8M-2D+1$ new unknowns. Thus the net cost is only $2D$ per shift. A solution with $Q=0$ forces every quotient to vanish. The leading lcm lower bound is $(64/3)Mh$, versus $16Mh$ from evaluation before coefficient and lower-order terms. This is why one can keep the coordinate order fixed.

### Using the geometric inputs at the new height

In the older orbit and genus-zero notes use only the deductions starting at the projected curve, not the preceding existence claims for short relations or the historical thresholds. Set $V=8M$, $m=2V$, and take the plane degree ceiling to be $B=16m$ (called $D$ or $d$ there, **not** the moment cutoff). Replace their $L$ throughout these deductions by $\mathcal L$ of main.md §1. The projection estimate above absorbs the additional 1 in the log-plus convention since $m^3$ exceeds the displayed error bound by more than one.

* If there are multiple boundary orbits, the separating projection and unimodular change give both partial degrees equal to total degree and a top form with distinct rational factors. These are the hypotheses of [Habegger, preprint Theorem 3](https://arxiv.org/abs/1608.04206). In the single-orbit case choose the nonvanishing coordinate on that orbit before projecting; distinct slopes preserve the residue degree.
* For a rational normalization, the smooth rational point and absolute irreducibility give [Poulakis, Theorem 2.3](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8615.pdf#page=4) with field discriminant 1. The resultant at the primitive parameter controls the denominator without assuming that the four individual polynomials have compatible primitive scalings. For a cubic factor the radical exponent is $(5/6)(12/11)=10/11$, so division by the common gcd costs at most the stated exponent 23 on the constant term. The separate $2^{210}$ guard pays for the resulting logarithm of the abc constant.
* For genus at least two, use the projected function field over the algebraic closure. For genus one apply the same height theorem only **after** descent to the rational plane model of the cover. Its degree is bounded by $32(B+2\cdot24B)=1568B$, so the theorem with degree ceiling $1600B$ over the rationals gives the factor $24000B$. The auxiliary field degree does not enter that exponent.

### Length and degree

The certified contact margin after the energy cut is at least $(2762969-2458748)10^{-9}$ before a loss below $10^{-40}$. Also $5b-4A-6a=481$. The zero-base ideal has 22nd power zero, so the inverse-square expansion has largest denominator exponent 23, covered by 24. The [support hypotheses](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/FactorialConditionMonicCondition.lean#L28-L56) quantify over the length and order parameters. At the last single-slot removal the complement has size **41**, not 42. The supported-power estimate then uses **42**. The 21-coordinate generic-lift box has side lengths $gP/((1+i)p^i)$, all integral. Dividing by the low-row simplex lower bound cancels all powers of $p$ and gives at most $21!(g/r)^{21}/\prod_{i=1}^{21}(1+i)$.

In the generic-lift contradiction, taking the leading coefficient **after** reduction modulo the curve preserves nonvanishing. The implicit translation clears denominators before evaluating the truncated parameter at the curve equation. The two units for that step, 41 vertical units and three further units fit inside the reserve of 100 even when charged at rate three. Multiplicity restoration uses the original eliminant before clearing, not differentiation of null-space membership.

The intersection in [nef.md](nef.md) counts different base values, not isolated points of the derivative ideal. In the common-locus case a curve maps to one base value, hence meets at most one selected target. One nonconstant local coordinate bounds the sum of orders on all branches above that target. The finite flat pullback contributes $\prod b_i$ to the center length, including inseparability; dividing by that factor gives the stated direction of the estimate.

Using $a=\lfloor47A/30000\rfloor-100$ gives

$$
D=\left\lfloor\frac{3d_0^{22}}{s^{22}\prod_{i=1}^{21}(1+30i)}\right\rfloor
=3002700430423764826139892154305384059.
$$

This is **not** a total-degree bound. The moment matrix needs only the degree of $C(i,Y)$; the quotient by $X-i$ is charged at the larger ambient bound $R$. If the specialization vanished identically, irreducibility would give $C\sim X-i$, impossible at the chosen point because the prime avoids $T-i$. The moment determinant is excluded before selecting that same prime.

### Final rounding

With $71+4D$ labels, length 22, depth 3 and $\log_2 k=426000255484$, the computed upper ceiling for $\log_2 F_{\rm AAC}$ plus two is

~~~text
62014793139954824403370953521489442054759807969763547248536452050
~~~

This lies strictly between $2^{215}$ and $2^{216}$. Since $h=\log H$ uses the natural logarithm, $H\ge T_3(216)$ implies $\log_2 h\ge 2^{216}+\log_2(\log 2)>2^{216}-1$. Thus the rounded criterion is sufficient. This argument does not establish that 216 is optimal.
