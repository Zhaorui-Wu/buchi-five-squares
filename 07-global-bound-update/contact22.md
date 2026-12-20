# Length 22 contact and generic lift

This note supplies the changed constants and checks for the 216 row. References to R6 are to **round7/round6/**, and references to Prior are to **round7/round6/previous/baseline/prior/**. As in **main.md**, $R=2^{2048}$, $n=22$, $p>k>R^{100}$, $P=p^{21}$, $A=2^{200}$. Degrees in the Witt variables are measured in raw units $p^j$ in slot $j$, divided by $P$ where indicated. We use the same AAC support and power-ideal lemmas in the general natural-number parameters stated in R6/previous/amp.md §2. The proof applies to this length because those inputs are uniform, not through any implication from the numerical height result at length 18.

## 1. Contact count

In Prior/pairs.md use
$$
 m=43,\quad q=27,\quad C=54,\quad L=10.83,\quad
 \sigma=.801880,\quad b_{\rm pair}=\sigma q,\quad d=AP/q .
$$
The two chart operations and Hermite ranks there use $L<b_{\rm pair}\le2L$, $2L<C$ and $b_{\rm pair}<C-L$, all satisfied. Their ordered blocks now have 21 entries each and one common slack coordinate. No step in those counts fixes the length except through the index range, energy and simplex dimension. The signed expression (3) there has the same polygon formula, with the two binomial weights $\binom{21}i,\binom{21}j$ and exponent $42$. The function certify in **budget.py** uses the integer triangulation and outward rounding of R6/previous/amp_check.py with these parameters. It gives a continuous mean greater than $.0027$.

To check the transfer to discrete arrays, the signed integrand is at least $-5C^2>-15000$, since the ten negative counts are bounded by $C^2/2$ and the overlap savings are nonnegative. A Lipschitz bound is $2C+5(C+L)+20L+(35/2)(C-2L)<1500$ as in Prior/pairs.md §3. The shell width $\eta=5nq/(2A)$, volume excess at most $2\eta$, corner displacement $\le5q/(4A)$, and rounding bound $200(C+1)q/(A5^{21})$ together cost less than $10^{-40}$ by the script.

Additionally require the positive-slot energy of $S$ alone to be at most $.824\cdot43d$. The cell argument in R6/lift.md §6 now discards a fraction of arrays bounded in volume units by $1.01$ times the upper tail of $\operatorname{Beta}(21,22)$ at $.8239$. Indeed $.8239(43+\eta)<.824\cdot43$. The exact binomial tail sums from 0 through 20 in 42 trials. The calculation includes index 21 as well for a conservative upper bound. There are fewer than $1460d^2$ choices for base exponents per array, so this costs less than $.0026$ in the same units. Therefore a nonzero $f$ remains with the above energy cut, total energy $\le43d$, raw degree $\le2AP$, minimum $T$-degree $\ge Ld$, and all five square contacts $\ge\lceil\sigma AP\rceil$.

## 2. Derivative transfer at length 22

Set
$$
 a=\lfloor 5\cdot1880 A/(6\cdot10^6)\rfloor-100,\qquad
 b=\lfloor\sigma A\rfloor-24.
$$
Use the first ten pair divisors to exponent $b$ with cap $b\sum_\nu w_{u_\nu}-1$. Apply R6/flow.md §§1–4 with the same 67 labels and charge $2L_3$ where $L_3$ is three times raw order on all $T$ slots and on $S_0$, and raw order on the positive $S$ slots. Here are the length-dependent changes.

* Use the exponential through term 21. The zero-base ideal has 22nd power zero and $21!$ is invertible. The flow identity and degree increase two per differentiation in root weights are unchanged. The cost test uses $5b-4A-6a\ge20$ and $2L/q\ge\sigma$, with height loss $12b/h<1$. For normalized degrees the bound $4A+6a<5A$ holds.
* Scale each of the two discrepancies at a mark by $[g]^{24}$ using the nilpotence calculation of Prior/main.md at length 22. To see the divisibility directly, write $G=[G_0]+V$ with $V^{22}=0$. In the localization at $G_0$ the geometric expansion of $G^{-2}$ uses terms $(-1)^j(j+1)V^j[G_0]^{-2-j}$ only through $j=21$. Thus $[G_0]^{24}$ is divisible by $G^2$ already in the polynomial ring by clearing the displayed powers. The same free-quotient localization as in R6/flow.md gives loss at most $24P$, covered by $b$. The substitutions at a pair and the power discrepancies therefore have the old $40A$ degree bound.
* The inverse triangular blocks are unchanged through the new last index. The degree $2+2l$ is at most 44, so the raw bounds $1000p^j,2000p^j$ on coefficients before and after solving a linear block still apply. The node calculation there bounds the sum of node weights by $(j+2)w-p^j$ for a tree of leaf weight $w$. Thus the previous 57 becomes $3(21+2)=69$. Keep the common clearing exponent $120aP$ on $\Pi_M\Pi_Y$ and $180aP$ on $\Pi_M$ after replacing root squares modulo discrepancies. All normalized multiplier bounds are below $2^{50}A$.

We conclude that $\mathcal U_0D_I f\in(N_1+\mathcal A)\mathcal D_{2^{50}A}$ for $L_3(I)\le3aP$ with $\mathcal U_0$ ordinary, nonzero at evaluation. Every derivative argument below uses the original $f$ before this multiplication.


## 3. Support and a starting eliminant

Use
$$
 \Gamma=4A,\quad \Delta_0=A/2^{40},\quad \Delta_1=A/2^{15},
 \quad e_0=2^{43},\quad e_1=2^{18}.
$$
The energy homogenization of Prior/energy.md fits since $2+43/27<4$. For each removal $\Gamma+1\le e_0\Delta_0$ and $41!e_0^{42}<R<p$. For the separate supported-power step $\Gamma+1\le e_1\Delta_1$. Removing all 42 positive slots of the two vectors costs $84\Delta_0$. In the $3n=66$ slots of the homogeneous computation the contraction factor is $3n+2=68$. As in R6/previous/amp.md §2, dehomogenize after this contraction and extract the two base residues. With $\lambda=84\Delta_0+\Delta_1$ this gives
$$
 E_*=68\Gamma\,42!\,e_1^{42}+\lambda+2<R/2.
$$
The nonzero ordinary $B_{\rm old}$ has degree and multiplier bound $E_*$ in a derivative identity of order at most $(\lambda+2)P$. Thus $B_0=\mathcal U_0 B_{\rm old}$ meets **main.md** §4 since $\lambda+3\le a$ and $2^{50}A<R/2$. We also need the unit-list assertion for **nef.md**. By the same support-existence lemma applied to just the original two vectors, removal of the 21 positive $S$ slots at cost $42\Delta_0$ gives a nonzero element independent of these slots, as in R6/log_shift.md §3. This is an assertion about the unmodified derivative ideal.

## 4. Generic lift

Use
$$
 r=A/2^{32},\qquad a_1=3(a-r-100),\qquad s=a_1-3\cdot42\Delta_0 .
$$
For an irreducible through-point factor $C$ as in **main.md** §4 with positive $S$-degree and total degree greater than one, keep $S$ as second variable. It has nonzero $S$ partial since $\deg C<R<p$. Use R6/lift.md §§2–4 with derivative ideals defined by $L_3(I)\le zP$. We give the size details for both eliminations if the generic lift were to fail.

1. In the determinant proving existence use auxiliary weights $(1+i)p^i$ on the 21 positive $S$ slots, raw weights elsewhere, and degree bound $44AP$ since $2+43/27<44$. Take $g$ the least multiple of $\operatorname{lcm}(2,\ldots,22)$ strictly above $44A$, so $g\le45A$ and $g>22r$. If the derivative list at $a_1$ has no common zero in the second positive slots over the generic point with the first positive slots free, the determinant modulo $F$ of R6/lift.md §2 gives a nonzero coefficient there independent of the second positive slots. The $21$-dimensional box-to-low-row ratio is at most $21!(g/r)^{21}$ even dropping the weight denominator. The low rows cost at most $rP$ in charge. The homogenized contraction has $45$ variables including the homogenizer, so factor 50 more than suffices. The bound $50\cdot44 A\,21!(g/r)^{21}<R$ gives the corresponding equation (2) of that note with degree and multiplier bounds $2RP$.
2. The implicit truncated translation and residue extraction in R6/lift.md §3 do not depend on length. They cost two units of normalized raw order, and give equation (3) there with degree and multiplier bound $10R$, free of the positive $S$ slots and nonzero modulo $C(x^P,v)$ for $v=y^P$. The latter plane equation is irreducible by the same separating-coordinate argument of R6/previous/projected-curve.md.
3. For the remaining 21 positive slots apply R6/previous/projected-curve.md §§3–6 with length of the vertical vector 21, parameter $e=100R$ and $2\cdot21-1=41$ vertical units. The univariate prefactor is bounded by $24e\,20!(e+1)^{20}<R^{22}<p$ and the homogeneous quotient contraction by $26e\,21!(e+1)^{21}+R<R^{23}$. Here the latter uses 24 homogeneous variables. The one truncated base action preserves the equation modulo increments of order $P$, and every vertical translation fixes it. Allow one further low vertical unit and one final base residue extraction. Restoring the full multiplicity $<R$ of $C$ in $B_{\rm old}$ and multiplying by the clearing factor of §2 gives an ordinary relation of degree and multiplier bounds below $R^{27}$, nonzero modulo $C$. More explicitly, before restoring multiplicity the quotient identity and all its multipliers fit $R^{23}+100R<R^{24}$, so powering and including $B_{\rm old}$ costs at most $R^{25}+2R$ before residue inversion and clearing. The derivative budget satisfies $a_1+r+3\cdot100\le3a$. The separate terms from $B_{\rm old}$ require only $\lambda+3\le a$ in raw units.

This contradicts divisibility of every ordinary relation at cutoff $R^{32}$ with representation bound $k/2$. Thus the generic lift exists. Finally use **nef.md** with the **different** weights and bound
$$
        w_i=1+30i,\qquad d_0=\left\lceil(2+30\cdot.824\cdot43/27)A\right\rceil .
$$
These use the energy cut of §1. An ordinary Witt derivative does not increase the energy of $S$ since Witt addition in this vector uses only its own slots of equal or lower index. The inequalities $d_0\ge s\max w_i$ and the resulting $122$-bit value of $D$ are verified in **budget.py**.
