# Shifted moments, derivative profiles and one generic lift

20 December 2026. This is a proposed global bound, with the external and earlier paper inputs of **previous/main.md**. It does not assume the first-null gcd premise in the separately supplied conditional note. No independent certification of this entire chain is claimed.

For five nonnegative roots with $Y_i^2=T+iS+i^2$ for $0\le i\le4$, set $H=\max_i Y_i$. Exclude $Y_i^2=(v+i)^2$ for some integer $v$. Put $T_0(t)=t$, $T_{j+1}(t)=2^{T_j(t)}$. The strongest candidate here is
$$ H<T_3(675). $$
There are two fallback versions, $T_3(702)$ without the nilpotent substitution and $T_3(852)$ with the previously used degree estimate. All three are far beyond computation. Here are the parameter choices and how the proofs fit together. In this file they supersede the individual notes' standalone numerical choices.

## 1. Inputs shared by the three versions

Use length 18, $R=2^{1104}$, $P=p^{17}$ and depth three. Assume the reverse height inequality in the version being proved. Orient the interval so $Y_4=H$. Retain the first 42 labels and mark equations of **previous/baseline/components.md**. Write $\mathcal A$ for the discrepancy space at the prime and $N_i$ for the successive null spaces, with $\mathcal D_z$ the multiplier space of normalized degree at most $z$. For all versions include $\prod_iY_i$ in the excluded integer. All its factors are nonzero by the initial reductions of **previous/baseline/prior/main.md**. Write $h=\log H$.

The three versions use different choices of data before selecting their respective primes. Within a version all arguments use exactly one prime. The property needed of an irreducible component $C$ is the following.

* It passes through the evaluated point and divides a specified nonzero ordinary $B_0$ of degree below $R$ in $(N_1+\mathcal A)\mathcal D_R$.
* It divides every ordinary polynomial of degree at most $R^{32}$ in $(N_1+\mathcal A)\mathcal D_{k/2}$.

For the fallback $852$, take **previous/main.md** §§1–2 with its $A=2^{45},B_0$ and degree cutoff $D$. Its argument needs just the subset with $N_1$ alone in the second condition. The stronger membership statement here is used for the flow version.

## 2. Parameters for the two new eliminations

For both new estimates use **previous/amp.md** §§1–2 with $A=2^{200}$, its $q,L,\sigma$ and $f$. Require also the second-coordinate energy restriction of **lift.md** §6. In the count the unexpanded simplex volume and the lattice cell count differ by a factor of at most $1+2\cdot10^{-10}$ by the error estimate in **previous/amp.md**. Even if the margin $7\cdot10^{-6}$ is measured against the former, the cost of discarding the unwanted monomials is less than $3.6\cdot10^{-6}$ in the same units. Thus one such nonzero $f$ exists.

Take
$$ a=\lfloor4281 A/10^7\rfloor,\qquad b=\lfloor .800514 A\rfloor-20,\quad
 \Delta_0=\lceil A/2^{40}\rceil,\quad r_0=\lceil A/2^{32}\rceil . $$
Here $a$ counts derivative order. It is unrelated to the number of labels or the shift. Apply the original support argument to $f$ to get $B_{\rm old}$ of degree and multiplier bound $<R/2$. This is a derivative identity before any null-space assertion. The ten pair divisors have common exponent $b$ and cap $b\sum_\nu w_{u_\nu}-1$ in cost units, as in **log_shift.md**. Define $m=1$ for the $702$ version and $m=3$ for the $675$ version.

Charge ordinary Witt increment multi-indices at rate $m$ times raw weight on every $T$ slot and the base slot of $S$, at rate one on the positive slots of $S$. Denote this integer charge by $L_m(I)$. It is subadditive for iterated coefficient extraction by homogeneity of Witt addition and monotonicity of the rates down the slot list. The only transfer used for the new degree bound is
$$
  \mathcal U_m D_I f\in (N_1+\mathcal A)\mathcal D_{2^{50}A}
       \qquad (L_m(I)\le maP).                                      \tag{1}
$$
For $m=1$ it is **log_shift.md** §§1–2. For $m=3$ add the 25 labels and 25 equations in **flow.md** §1 before choosing the prime, and use §§1–4 there. Its charge is $2L_3(I)$. Its ordinary clearing factor $\mathcal U_0$ is denoted here by $\mathcal U_3$. In each case $\mathcal U_m$ has degree $<2^{50}A$ and is nonzero at the target. Thus $B_0=\mathcal U_m B_{\rm old}$ satisfies the first condition. The degree of its representation is bounded by $R/2+2^{50}A<R$. The support identities and their derivative manipulations are always performed before using (1).


## 3. Generic lift with two derivative rates

Use **lift.md** with $W$ the positive slots of $S$, $Z$ those of $T$, $x=T_0,y=S_0$, and
$$
 a_1=m(a-r_0-40),\qquad s_*=a_1-34m\Delta_0,\qquad
 w_i=1+26i,\qquad d_0=\left\lceil(2+26\cdot .89\cdot70/51)A\right\rceil .
$$
Let $g$ be the least multiple of $\operatorname{lcm}(w_1,\dots,w_{17})$ strictly above $d_0$. The adjusted degree in the first determinant is raw except on $W_i$, of weight $w_i p^i$. The arithmetic check gives $g>w_i s_*$ and the contraction bound in **lift.md** §1 with $r=r_0$.

For the derivative ideals $J_z$ of that proof use $L_m(I)\le zP$. The generic lift in §2 must still exist. Indeed for a nonlinear component $C$, take $F^P=C(x^P,y^P)$ and note $F_y\ne0$, since $d=\deg C<R<p$. If the lift failed, the determinant modulo $F$ on the list $J_{a_1}$ would use low rows of weight $\le r_0P$ in the positive $S$ slots only, costing $r_0P$. Its contraction gives (2) of **lift.md**. The truncated implicit translation, residue extraction and full second projection in §§3–4 of that note together cost at most $38mP$ more. Hence
$$ a_1+r_0+38m\le ma . $$
The separate terms restoring $B_{\rm old}$ need only one further base extraction and are covered by $68\Delta_0+\Delta_1+3\le a$ in the notation of **previous/amp.md**. All the degree bounds in §§2–4 are unchanged, since the new charge only changes which derivatives are listed and none increases the adjusted degree. In particular $p>k>R^{40}$ suffices. Applying (1) to the resulting ordinary relation yields one in $(N_1+\mathcal A)\mathcal D_{k/2}$ of degree $<R^{32}$ nonzero modulo $C$, a contradiction. This proves existence of the lift over the generic point with all of $Z$ free.

For the other determinant, before quotient or contraction, use the mixed list of raw order $\le34\Delta_0P$ as in **lift.md** §5. Its charge is at most $34m\Delta_0P$. Each row of raw weight $w\le s_*P$ uses additional $S$-positive charge at most $w$. Translating transversely in the base of $S$ now costs **$m$ per unit**. Hence every coefficient of order strictly less than $(s_*P-w)/m$ vanishes in that row at the lift. With $Q$ the nonzero determinant coefficient independent of $W$, the argument of §5 gives
$$
 \operatorname{ord}_F Q\ge
 \sum_{\alpha\in\mathbb N^{17}}\frac{(s_*P-\sum_i p^i\alpha_i)_+}{m}
 \ge\frac{(s_*P)^{18}}{m\,18!\prod_i p^i}.
$$
The first inequality is valid without rounding down, since an order of vanishing is integral. The weighted degree of $Q$ is at most $Nd_0P$ with $N=(gP)^{17}/\prod_i(w_i p^i)$. Since $F$ involves only the base slots, the required cutoff is
$$
 \boxed{\displaystyle D=\left\lfloor
 \frac{m\,d_0\,18!\,g^{17}}{(\prod_i w_i)s_*^{18}}
 \right\rfloor .}                                                  \tag{2}
$$
This includes degree one. The largest version of the improvement multiplies the denominator by $3^{18}$ and the numerator by $3$, a net gain of $3^{17}$ before flooring. For $m=3$ the cutoff is exactly
$$ D=1500817361548655254536905144482021033383991463864258455627 <2^{190}. $$


## 4. A linear number of moment labels

Return to the ordered integer coordinates $(x,y)$ of **shift.md**, larger absolute value first, with powered slots $X,Y$. This ordering is independent of §3. Use
$$
 b_0=\max(20,\lceil\log_2(16D)\rceil),\quad B=2^{b_0},\quad
 c=B^{-2^{422}},\quad k=R^{100}/c,\quad
 M=8(D+2)^2,\quad J=16Mh .
$$
We use the moving-curve input (A) of **previous/baseline/prior/moving_avoidance.md**. Under $h>B^{2^{426}}$, **shift.md** §§1–2 give a shift $1\le a_0\le12D$, a modulus $t=|x-a_0|$, and one list
$$
 v_j=u y^j+t w_j,\quad |v_j|\le t\exp(-2ch),\qquad
 \Delta=\det(v_{i+j})_{0\le i,j\le D}\ne0 .
$$
All data are fixed before the prime. Use $t,u,v_j,w_j$ as additional labels, with the equations in **shift.md** §3. The label count is $44+2(2D+1)$ plus 25 only for $m=3$. Both the number of equations and the number of divisor positions are smaller. Include $xy t\Delta\prod_i Y_i$ as the exclusion integer. Its log-plus height is at most $(12+3(D+1))h+\log((D+1)!)<kJ$. The label and coefficient conditions follow from §3 there, as $J/F_{\rm AAC}\ge16M$ once $h>F_{\rm AAC}$, and $\log B<16M$.

Use a shorter amplification than in that standalone note. With $w=\log(t)/h\in[3/2,3]$ put
$$
 N_0=R^4/c,\qquad g_0=N_0-2R^2+1,\qquad
 \text{middle cap}=N_0(w-c)+4R^2 .
$$
The exponent is $g_0$ on the single divisor $t$, with the usual padding. Slack is at least $R^4-10R^2>1$ and the cap is positive. In each row identity of **shift.md** §3 the factor $C(a_0,Y)$ is nonzero for every irreducible through-point $C$ of degree $\le D$, since $p\nmid t$. Some corresponding row $L_i$ is nonzero at evaluation since $p\nmid\Delta$. Writing $m_C$ for the full multiplicity in $B_0$, the same expansion gives
$$
 (B_0/C^{m_C})L_i^{N_0}\in N_2 .
$$
Terms restoring $B_0$ are permitted because $N_1+\mathcal A$ is available in the second step. All multiplier degrees are at most $5R^2+(2D+1)N_0<k/2$, and the cost at most $2R+N_0(w-2c)$. The equations for $t$ and the moments suffice for the discrepancy terms.

## 5. Last projection and exact budget

Use the localized set of **previous/main.md** §3 with witness degree $N_0$, ordinary cutoff $R^{32}$ and representation cutoff $k/2$. Its gcd divides $B_0$. A through-point factor of this gcd has both properties in §1 by witness 1, so its degree is at most $D$. The witness $L_i^{N_0}$ in §4 then removes this factor from the gcd, a contradiction.

Project the gcd family by the Sylvester argument of **previous/baseline/components.md** §6. At most $R+1$ witnesses are used. The univariate degree is at most $R^{64}$, with total multiplier budget $k/2+(R+1)N_0+2R^{64}$. The nonvanishing product has degree at most $(R+1)N_0+R$ and cost below $R^9/c$ using the label bound $4M$. Take
$$ j_*=R^{14}/c,\quad K=R^{80}/c,\quad\delta=R^{-4}. $$
Then $j_*\delta>R^9/c+1$, $j_*(R^{64}+R)<K$, and $k/2+(R+1)N_0+2R^{64}+4K<k$. This permits the last geometric series of **previous/baseline/components.md** §3 with the unchanged divisor and cap. All slacks of one in cost units suffice as $J/h=16M<k$. The contradiction follows.

Finally **budget.py** uses the exact label counts, $n=18$, depth three, $\log_2 k=110400+b_0\,2^{422}$ and the binary logarithm ceilings of **previous/baseline/components.md** §7. It verifies the following sufficient arguments, including $2^{t_{\rm top}}>b_0\,2^{426}+2$ in every row, so the reverse height assumption supplies both required lower bounds on $h$.

| elimination | bit length of $D$ | $b_0$ | $t_{\rm top}$ in $T_3$ |
|---|---:|---:|---:|
| previous | 367 | 371 | 852 |
| logarithmic translation and lift | 217 | 221 | 702 |
| nilpotent flow and lift | 190 | 194 | 675 |

The middle step still uses moving-curve avoidance. Neither the small number of rows in a separate conditional argument nor the fact that each surviving irreducible factor has bounded degree removes that dependence.
