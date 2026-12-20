# A three-step prime test on individual components

Working paper, 20 December 2026. All new arguments below are on paper. They use the AAC prime-vanishing theorem, the contact and elimination lemmas in the included previous package, and, for the version with moment rows, the previous moving-curve height argument. The numerical check is separate from the algebra. We have not proved that the exceptional components defined below are absent.

## 1. The reduction

Put $T_0(t)=t$, $T_{j+1}(t)=2^{T_j(t)}$. Use the first parameter set of **prior/main.md** and write
$$
 n=17,\quad R=2^{1104},\quad P=p^{16},\quad
 h=\log H,\quad H^2=T+4S+16,\qquad Y_i^2=T+iS+i^2 .
$$
The roots are nonnegative after taking absolute values, $Y_4=H$, and we consider only nonconsecutive windows. All logs without subscript are natural. We work at large $H$, so $TS\ne0$. Indeed $T=0$ gives $(H/2)^2-Y_1^2=3$ and $S=0$ gives $Y_1^2-Y_0^2=1$. Order the two coordinates as $(x,y)$ with $|x|\ge |y|$, so $H^2/6\le |x|\le H^2$ and $1\le w_x\le2$, $0\le w_y\le2$ for $w_z=\log\max(1,|z|)/h$. Write $X,Y$ for the corresponding base slots raised to $P$. The marked forms always use the original order $T,S$.

At a prime $p$ let $\mathcal B_p$ be the full space of bounded ordinary eliminants of the five-contact space, exactly as defined in **finite-branch.md**. Its defining input has degree bound $2AP$, energy bound $33AP/26$, $A=2^{28}$, and the first-row contact conditions of **prior/pairs.md**. The representation uses derivatives up to $67P$ and multipliers of degree at most $EP$, where
$$ \Gamma=\lceil85A/26\rceil,\qquad E=53\Gamma\,32!(\Gamma+1)^{32}+68<R.$$
In particular $\mathcal B_p\ne0$ for $p>R$. Let $G$ be the gcd of the nonzero polynomials in the span of all Hasse partial derivatives of orders 0 through 73 of the entire space $\mathcal B_p$. The coefficient field is $\overline{\mathbb F}_p$.

Give $X^iY^j$ the weight $iw_x+jw_y$. Call a polynomial **separated** if it has one monomial of maximal weight and all others are at least $\delta=R^{-4}$ below it. A single monomial qualifies. The following assertion is our primary result.

**Component test.** Fix an integer $0\le D\le R$. If a nontrivial window has $H\ge T_3(t_D)$ with the threshold in §7, then for some prime $p>k$ (with $k$ specified in §§3–4) there is an irreducible polynomial $C$ over $\overline{\mathbb F}_p$ with all four properties
$$
 C\mid G,\quad C(\bar x,\bar y)=0,\quad \deg C>D,\quad C\text{ is not separated}.
$$
Moreover $C^{74}$ divides **every** element of $\mathcal B_p$. Here the exponent 74 follows from the derivative argument of **finite-branch.md**. The prime can avoid any prescribed nonzero integer of log-plus height at most $R^2 h$. In particular these conclusions cannot be disposed of by attributing them to any fixed finite list of primes with total log at most $R^2 h$.

In fact the same $C$ divides every ordinary relation of degree at most $R^2$ obtainable at the penultimate step with the explicit multiplier bounds in §6, even after localization at the evaluation point. This last clause allows a different auxiliary factor for every relation, provided that factor is nonzero at the point. All the quantifiers over relations are simultaneous at the same prime.

The new point is that the test uses the **largest degree of an individual relevant irreducible factor**. There is no need to bound the sum of their degrees by $D$, their multiplicities by $D$, or their number by $D$. In particular a finite residual intersection of many components is allowed. A large irreducible factor away from the evaluation point need not be included in the moment matrix. The choice of which factors occur can depend on the prime.

## 2. First step and conventions

Use the integer prime-vanishing criterion with depth $s=2$ or 3. See **prior/criterion_budget.md** and **prior/null-transfer.md** for the source and the dictionary. Degrees in slot variables are divided by $P$ below. The cost of each slot monomial is its degree in each labeled variable times the corresponding $w_z$, summed with these normalized degrees. Use $\tau_z=w_z h/J$. Hence the cost cap in a null step is $\gamma J/h$. Write $N_j$ for the null space at depth $j$ and $\mathcal D_u$ for polynomials of normalized degree at most $u$. Products of spaces mean spans. Write $\mathcal A$ for the discrepancy subspace.

Use the 42 labels, 20 mark equations, ten pair divisors, and the first-step threshold of **prior/main.md**, with $b=\lceil4A/5\rceil+1$ as in **finite-branch.md**. All input checks work for $J\ge64h$, $J/h\le k$, $k\ge R^{14}$ and $h$ larger than the budget in §7. Specifically, the derivative allowance through $140P$ follows from $\sigma A-19(141)\ge b$ with $\sigma=.80001$. The cost gain is at least $4-12b/h>1$. Thus the first-step cap $b\sum_\nu w_{u_\nu}-1$ is nonnegative and the normalized slack is $h/J$. The argument for divisibility in the first null step applies simultaneously to all contact polynomials at the one supplied prime.

At that prime fix any nonzero $B_0\in\mathcal B_p$. Thus
$$ B_0\in N_1\mathcal D_E,\qquad \deg B_0\le E<R. $$
Every Hasse derivative of order at most 73 of every member of $\mathcal B_p$ has this same type of representation by **finite-branch.md**. We will project ordinary polynomials only once, in §6.

All steps after the first use one nontrivial positive divisor and nine copies of 1 with exponent zero. For these steps, a test $F$ of degree at most $k$ and cost at most the stated cap belongs to $N_{j+1}$ if it lies in
$$ \big(\langle U\rangle+\mathcal A+N_j\big)\mathcal D_k, $$
where $U$ is the base-slot image of the powered divisor. Each $N_{j+1}$ contains $N_j$. In particular every member of $(N_j+\mathcal A)\mathcal D_k$ evaluates to zero at the chosen prime. Every member of the discrepancy space vanishes because each defining integer relation holds exactly in the Witt evaluation, and each discrepancy monomial has positive weight. We check each product representation before using it.

## 3. A last step that handles all separated factors at once

Suppose a nonzero product
$$ L_0 B_1\in (N_j+\mathcal A)\mathcal D_{d_0} $$
is available, with $L_0$ nonzero at the integer evaluation and $B_1$ a product of separated factors in $X,Y$. The constant 1 is allowed. Then $B_1$ is separated, since using a nontop term in any factor costs at least $\delta$. Normalize its top coefficient to one, writing $B_1=M_0+Z$ with $M_0$ a monomial.

Fix integers $j_*,K$ **before** selecting the prime, with $j_*\deg B_1\le K$ and $j_*\delta\ge1+\operatorname{cost}L_0$. By a finite geometric series there is a polynomial $Q$ of degree at most $3K$ with
$$ Q B_1=(XY)^K-\frac{(XY)^K}{M_0^{j_*}}(-Z)^{j_*}. $$
Indeed multiply $\sum_{i<j_*}M_0^{j_*-1-i}(-Z)^i$ by $(XY)^K/M_0^{j_*}$. The second term has cost at most $K(w_x+w_y)-j_*\delta$.

Use the integer polynomial $\operatorname{sgn}(xy)\mathsf X\mathsf Y$ to exponent $K$ for the last divisor, where the two indeterminates stand for the two integer labels. Its unpowered logarithmic size is at most $4h$. Use cost cap $K(w_x+w_y)-1$, allowed with slack $h/J$. Then
$$ F=L_0\big((XY)^K-Q B_1\big) $$
has the required cost and belongs to the last null space provided $d_0+3K\le k$ and $\deg L_0+4K\le k$. At evaluation the second term vanishes by the previous step and exact discrepancies, and the first is nonzero because we exclude primes dividing $xy$. This is a contradiction. The top monomial and $Q$ were chosen after the prime, but the divisor and the cap were fixed before it.

### The version without any lattice

When $D=0$, take $s=2$, $a=42$, $k=R^{14}$ and $J=64h$. Prescribe any $M'\ne0$ with log-plus height $\le R^2h$ and use $M'xy$ for the exclusion integer, within $kJ$. Use $j=1$, $j_*=R^8$, $K=R^{13}$. The bounds for §3 will follow in §6. No moving-curve estimate or auxiliary moment labels are needed in this case.

## 4. One moment matrix shared by all small factors

Now take $1\le D\le R$, $s=3$. Put
$$ B=2^{\max(20,\lceil\log_2(2D)\rceil)},\quad c=B^{-2^{422}},\quad
 W=R/c,\quad k=W^{40},\quad M=8(D+2)^2,\quad J=16Mh.$$
Here $B$ is a numerical radius, distinct from the polynomials $B_i$. Assume $h>B^{2^{426}}$ in addition to the prime budget. By **prior/moving_avoidance.md**, no nonzero polynomial of degree at most $2D$ with absolute coefficient bound $\exp(4ch)$ vanishes at $x,y$, since we may use radius $B$ there.

Let $t=\lceil e^{Mh}\rceil$. Use the moment construction of **prior/main.md**, §4, replacing the two index sets by total degrees $\le D$ and $\le 2D$. It gives
$$ v_\beta=u x^{\beta_1}y^{\beta_2}+t w_\beta,\qquad 0\le u<t,\qquad
 |v_\beta|\le t e^{-2ch},\qquad |w_\beta|\le 1+e^{4Dh} $$
and $\Delta=\det(v_{\alpha+\beta})_{|\alpha|,|\beta|\le D}\ne0$. To check the changes, the long list length $l'=\binom{2D+2}{2}$ is at most $3(D+2)^2$, $l'\exp((4D+4c)h)<t$, and $(l')^{l'+2}<\exp(2ch)$ since $ch>B^{2^{425}}$. These are the dual and grid margins in the earlier proof.

Add the $t,u,v_\beta,w_\beta$ labels and the $l'$ equations above. Use
$$ a=44+2l',\qquad M_{\rm exc}=M'xy\Delta .$$
All log-plus sizes are $\le J/4$, and $\log|\Delta|\le\log(l'!)+l'(Mh+1)$. Thus the exclusion integer is within $kJ$ for any $M'$ as above. There are $20+l'$ equations of degree at most $2D+1$ and coefficients bounded by 16. The ten divisor positions fit the same $a$. Put
$$ N=W^6,\quad g=N-2R^2+1 . $$

The middle step uses $t$ to exponent $g$ with cap $N(M-c)+4R^2$. Its slack in cost units is at least $Nc-(2R^2-1)M-4R^2>1$. The last step uses the signed product in §3 with
$$ j_*=W^{16},\qquad K=W^{24}. $$
All exponents are below $k$. All these choices precede the prime. We have $M\le 72R^2$ and $J/h\le k$.

## 5. A separate test for each small component through the point

For $D\ge1$ and at the returned prime, consider each irreducible factor $C_i$ of $B_0$ through the evaluation point of degree $\le D$. Write $m_i$ for its full multiplicity in $B_0$, so $m_i\le E$. We allow repeated components and do not need to know the number of large components.

For each $C_i=\sum_\beta \lambda_{i\beta} X^{\beta_1}Y^{\beta_2}$ choose a row $\alpha$ of the **same** moment matrix making
$$ V_i=\sum_\beta\lambda_{i\beta}v_{\alpha+\beta,0}^{P} $$
nonzero at evaluation. This is possible because $p\nmid\Delta$. Its normalized degree is at most 1 and its cost at most $M-c$ since $ch>1$. The base-slot identity from the shared moment equations is
$$ V_i=U_i C_i+t_0^P Z_i+E_i,\qquad U_i=u_0^P X^{\alpha_1}Y^{\alpha_2}, $$
where $Z_i$ is the corresponding sum of $w_{\alpha+\beta,0}^P$ and $E_i$ the sum of the $P$-powers of the corresponding base discrepancies with the same coefficients. Hence $E_i\in\mathcal A$. Each summand has degree at most $2D+1$.

Write $J_i=B_0/C_i^{m_i}$. We claim
$$ J_i V_i^N\in N_2. $$
Expand the power. A term with an $E_i$ is absorbed by $\mathcal A\mathcal D_k$. A term containing $m_i$ copies of the first summand, when multiplied by $J_i$, has the factor $B_0$ with its bounded first-step representation. Every other term without discrepancy has at least $N-m_i+1\ge g$ copies of $t_0^P$. Thus the required membership holds in the product with $\mathcal D_k$. A simultaneous bound on all multipliers is $5R^2+(2D+1)N<k$. The whole test has degree at most $2R^2+N$ and cost at most $4R^2+N(M-c)$, as required. In particular we never divide a null-space member by an irreducible polynomial.

## 6. A common factor after localization and removal of intersections

Set $j=s-1$, and let $L=R^2$ for $D=0$ or $L=W^7$ for $D\ge1$. At the prime chosen by the criterion, form the **set** $\mathcal Q$ of nonzero ordinary polynomials $Q(X,Y)$ satisfying
$$
 \deg Q\le R^2,\qquad
 U_Q Q\in(N_j+\mathcal A)\mathcal D_{k/2}
 \quad\text{for some } U_Q\in\mathcal D_L
 \text{ nonzero at the Witt evaluation}.
$$
Here $U_Q$ can involve all available slot variables. This is a bounded version of taking the ideal of relations locally at the point and contracting it to the two base coordinates. No equality with the unrestricted localized ideal is needed. In particular, if $U_Q Q^a$ has the required representation with $a\deg Q\le R^2$ and $a\ge1$, then $Q^a$ belongs to this set.

It contains $B_0$ and all nonzero polynomials used to define $G$, with $U_Q=1$. If $D\ge1$, it contains each $J_i$ in §5, with $U_{J_i}=V_i^N$ of degree at most $W^6$. Therefore $G_{\rm loc}=\gcd\mathcal Q$ divides $G$, and no irreducible factor of $G_{\rm loc}$ through the point can have degree at most $D$. For $D=0$ the last assertion is automatic.

We prove that $G_{\rm loc}$ must have a nonseparated factor through the point. Although $\mathcal Q$ need not be a vector space, its gcd can be computed from at most $R+1$ elements. Start with $B_0$ and, for every distinct irreducible factor of $B_0$, take one element attaining its minimum multiplicity in $\mathcal Q$. This chooses at most $1+\deg B_0$ elements, with multiplicities minimized separately. The gcd of their linear span is unchanged.

Let $U_*$ be the product of a witness $U_Q$ for each selected element. It evaluates to a nonzero scalar. Each selected $U_*Q$ belongs to $(N_j+\mathcal A)\mathcal D_{k/2+(R+1)L}$. Apply the bounded projection in **finite-branch.md** to the selected ordinary polynomials, with degree bound $R^2$. It gives a nonzero $A_1(X)$ of degree at most $R^4$ and, after multiplication by $U_*$,
$$
 U_* A_1(X)G_{\rm loc}\in (N_j+\mathcal A)\mathcal D_{d_0},
 \qquad d_0=k/2+(R+1)L+2R^4 .
$$
Only ordinary polynomials enter the Sylvester determinant. The witness factors are restored by multiplication, never by division in the null space.

Suppose now that all irreducible factors of $G_{\rm loc}$ through the point are separated. Split $G_{\rm loc}=L_* S_*$ with $L_*$ comprising all factors away from the point and $S_*$ the factors through it, including multiplicities. Set $L_0=U_*L_*$ and $B_1=A_1(X)S_*$. The latter is separated since $w_x\ge1$. The former is nonzero at evaluation. We have $\deg L_0\le(R+1)L+R$ and $\deg B_1\le R^4+R$.

* For $D=0$ every label has cost at most 16. Thus $\operatorname{cost} L_0\le16((R+1)R^2+R)<R^4-1$. Here $j_*\delta=R^4$, $j_*\deg B_1\le R^{13}$, $d_0+3K\le k$ and $\deg L_0+4K\le k$.
* For $D\ge1$ every label costs at most $4M$. Thus $\operatorname{cost} L_0\le4M((R+1)W^7+R)< W^{12}$ using $M\le72R^2$. Here $j_*\delta>W^{12}+1$ because $W>2R$, $j_*\deg B_1\le W^{24}$, $d_0+3K\le k$ and $\deg L_0+4K\le k$.

In either case §3 gives a contradiction. This proves the component test and the additional assertion that the same component divides every element of $\mathcal Q$. The mechanism works even if many components meet at the evaluation point. Vanishing of separate tests there would not suffice without the bounded projection.

## 7. Actual size of the criterion

Use the functions **arithmeticInProof_16** and **towerConstantsSize_2** of [TripleLogb.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean) together with **towerConstantsSize**, **arithmeticInProof_27** and **logSqrtLog** of [DepthCondition.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/TowerConstants/DepthCondition.lean). In **prior/criterion_budget.md** keep $n=17$ and replace the local parameters in that expression by
$$ c_{\rm local}=(4s+2)(2s+3)a,\quad d=c_{\rm local} n,\qquad
 U=Z^{(4s+14)d+10(s+2)},\quad E_{\rm local}=Z^{4s+12}. $$
This specializes the exact threshold for both depths. The same integer log ceilings as in that note give an upper bound $F_{\log}$ for $\log_2 F$. Put $t_D=\operatorname{bitlength}(F_{\log}+2)$, as computed in **threshold.py**. Then $H\ge T_3(t_D)$ ensures $h>F$. For $D\ge1$ it also gives $h>B^{2^{426}}$ since the routine checks $2^{t_D}>2^{426}\log_2 B+2$. The latter assertion also follows from the displayed formula for the majorant, which includes $8\log_2 k\ge320\cdot 2^{422}\log_2 B$.


| $D$ | coordinate bound $a$ | $t_D$ | Necessary property of a curve if $H\ge T_3(t_D)$ |
|---:|---:|---:|---|
| 0 | 42 | 72 | A common component through the point has nearly tied leading terms |
| 1 | 56 | 491 | Such a component has degree greater than 1 |
| 17 | 1,304 | 495 | Its degree is greater than 17 |
| 1,104 | 4,881,934 | 507 | Its degree is greater than 1,104 |
| $\lfloor E/74\rfloor$ | $44+(2D+1)(2D+2)$ | 2688 | Impossible by the $74$-fold divisibility |

In particular, under the same paper inputs as the earlier bound we get $H<T_3(2688)$. The small change in the last row is incidental. The other rows are **necessary conditions on surviving counterexamples**, not general height bounds.

### A common direction, independent of the prime

In the $D\ge1$ version we can strengthen the assertion by replacing $\delta$ throughout by $cR^{-4}$. Indeed $j_*\delta=W^{12}/c^3>W^{12}+1$. Both $w_x,w_y$ exceed $4c$ by applying the moving avoidance result to the linear polynomials obtained by subtracting the actual coordinates. For any unseparated factor, the top two exponents differ, up to sign, by a positive multiple of a primitive vector $(a',-b')$ with $1\le a',b'\le\lfloor E/74\rfloor$. The bound on the weighted difference forces opposite signs. For $D=0$ use the original $\delta$ and allow $a'=0$.

For every qualifying prime the direction is the same. Two such differences would have integer determinant of absolute value at most $2R\delta/w_x<1$, by eliminating $w_y$. Thus an integer window above a given test threshold requires **both** a common rational direction of its log weights and recurrent large-multiplicity components aligned with that direction at primes outside every allowed exclusion list.


### Scaling with the original elimination bound

For fixed depth and length the logarithm of the criterion threshold is $O(a\log k)$ for the parameter choices here, by the explicit formula, since $\log a=O(\log k)$. In the zero-cutoff version this is $O(\log R)$. For $D\ge1$ it is
$$ O\!\left((D+2)^2\left(\log R+2^{422}\log(2+D)\right)\right) $$
with the geometry inputs fixed. Thus for bounded $D$ the new arithmetic stage has polynomial cost in $R$ in the bound for $h=\log H$. For $D$ polynomial in $\log R$ the bound for $\log_2 h$ is polynomial in $\log R$. This refers to the explicit test cost as its degree input varies. It does not claim a family of contact constructions for all lengths.

To get a global bound at that scale one must still rule out the large irreducible components specified here. There is no justification for assuming that the ordinary eliminant is generic or that only finitely many common zeros occur. In particular, the use of 42 labels alone does not prove $H<T_3(72)$.
