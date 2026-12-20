# A shifted test using the degree in one coordinate

20 December 2026. Research manuscript. No end-to-end proof verification is claimed. Use $T_0(u)=u$, $T_{j+1}(u)=2^{T_j(u)}$, and let $Y_i^2=T+iS+i^2$ for $0\le i\le4$ be an integer window, excluding $Y_i^2=(v+i)^2$ for integral $v$. Use absolute values of roots and reverse if necessary so $Y_4=H=\max_i |Y_i|$. Write $h=\log H$.

**Theorem.** Every such nonconsecutive integer window satisfies $H<T_3(216)$. The 22-slot argument gives this bound; the 18-slot calculation is included for comparison:
$$
                    H<T_3(232)\quad(n=18),\qquad
                    H<T_3(216)\quad(n=22).
$$
The 18-slot version keeps the earlier first-step parameters. It tests the new intersection argument independently of the length change. The shorter numerical bound uses **contact22.md** as well. Neither bound assumes that a first-null family is relatively prime.

## 1. Exactly what is imported

Let **R6** mean the directory **round7/round6/**. Use the prime-vanishing statement of R6/previous/baseline/prior/criterion_budget.md and the discrepancy dictionary in null-transfer.md there, with the integer ceiling of R6/budget.py. Use the first contact, derivative and projection lemmas indicated below. For the integer-height part we take the *all-genus short-relation estimate* from [the arithmetic synthesis](height/T3-rational-elliptic-residual-shifted-461-311-284-hypotheses.md) and the companion notes in `height/`. Here is the precise input in our notation. We use the original largest degree parameter of their 284 row even though the new geometric cutoffs are smaller.
$$
\begin{aligned}
 M&=1500817361548655254536905144482021033383991463864258455627,\\
 B_s&=2^{194},\quad B=256 M,\quad
 K_0=252\lceil\log_2 B\rceil+2\cdot10^9\lceil\log_2(24000B)\rceil,\\
 C_0&=12+4\cdot194+K_0=426000050684,\quad c=2^{-C_0}.
\end{aligned}
$$

**Input at the integer point.** A nonzero integral relation at $T,S$ of total degree at most $8M$ and log maximum coefficient at most $B_s^4(1+4ch)$ produces a physical projected equation with height parameter at most
$$ \mathcal L=(16M)^3+8B_s^4+32B_s^4ch . $$
The independent group's genus split excludes this if $\log_2 h$ exceeds all four of
$$
\begin{gathered}
 K_0+\max(3\lceil\log_2(16M)\rceil,4\cdot194+3)+14,\qquad
 4\cdot10^{16}\lceil\log_2(24000 B)\rceil+10,\\
 (4\cdot10^{16}+10)\lceil\log_2(15B)\rceil,\qquad
 2^{210}+\lceil\log_2(24 B)\rceil+10 .
\end{gathered}
$$
These are the slope and additive guards checked in budget.py. In particular $32 B_s^4 c\,2^{K_0}\le1/128$. We import the geometric estimates and their external inputs, including the rational and elliptic cases. For the use of those estimates at the new parameters, see [the interface checks](checks.md). **We do not infer this input from their final bound at 284**, which does not imply it at the new heights.

For either row suppose $H\ge T_3(t)$ at the stated $t$. Then $\log_2 h>2^t-1$ and the four guards hold, as checked in **budget.py**. In both rows put $R=2^{2048}$ and $k=R^{100}/c$, so $ch>R^{200}$. The extra room in $R$ concerns ambient polynomial degrees. It does not enter $M$ or the short-relation bound.

## 2. A shift in the first coordinate even when it is smaller

Use the elementary reductions of **round7/main.md** §2 and its separate $T=4$ test in **round7/lines.md**. Thus $T\ge H/4,\ |S|\ge H/4$, the five roots are positive and $\max(T,|S|)\le H^2$. For $n=18,22$ respectively set
$$
 D=234415769920759502749862088259383887434367,\qquad
 D=3002700430423764826139892154305384059 .
$$
These are upper bounds on the **degree in $S$ alone**. Both are below $M/4$. Always shift $T$, with no permutation of the marks or change of cheap derivative direction.

We claim that for some $1\le i\le24M$, $t_0=T-i>H^{8/9}$ divides no $P(S)$ for nonzero integral $P$ of degree at most $2D$ and coefficients at most $\exp(4ch)$ in absolute value. Otherwise select such a polynomial $P_i$ for every shift. Interpolate
$$
 Q(i,Y)=P_i(Y)U_i(Y),\qquad
 \deg Q\le8M,\quad\deg U_i\le8M-2D
$$
in the ordinary unshifted coordinates $X,Y$. The excess of unknowns is $\binom{8M+2}2-24M(2D)>0$. A nonzero solution has $Q\ne0$. There are fewer than $B_s^2$ rows with log coefficient bound $8M\log(24M)+4ch$. A full-rank minor and one further column give integral coefficients of log size at most $L=B_s^4(1+4ch)$ by the factorial determinant bound. This includes the rank-zero case by taking a coordinate vector.

The lcm of the $T-i$ divides $Q(T,S)$ and has log at least
$$
 (8/9)24Mh-\binom{24M}2\log(24M)>16Mh+L+2\log B_s.
$$
Indeed pairwise gcds divide the shift differences and $4B_s^4c<1/1024$. The right side bounds $\log^+ |Q(T,S)|$, so the evaluation vanishes. This contradicts §1. This shift proof retains the old short-relation budget despite the lower bound $T\ge H/4$ replacing a quadratic lower bound.


## 3. Choosing the arithmetic data and the prime

Apply R6/shift.md §2 with $y=S$ and modulus $t_0$. It gives integers
$$
   v_j=u S^j+t_0 w_j\quad(0\le j\le2D),\quad
   \Delta=\det(v_{i+j})_{0\le i,j\le D}\ne0,
$$
with $0\le u<t_0$, $|v_j|\le t_0\exp(-2ch)$ and $|w_j|\le1+|S|^j$. Indeed the dual first minimum exceeds $\exp(4ch)/t_0$ by §2 and the grid estimate $(2D+1)^{2D+2}(D+1)<\exp(2ch)$ holds. Put $M_1=8(D+2)^2$, $J=16M_1h$, depth 3. Keep the 67 labels and equations of R6/main.md §§1–3 including the flow labels, then add $t_0,u$ and the $2(2D+1)$ moment and quotient labels, with the shift and moment equations. This gives $71+4D$ labels. All equation and divisor counts are smaller. Use the exclusion integer $TS t_0\Delta\prod_iY_i$, nonzero with log absolute value below $(12+3(D+1))h+\log((D+1)!)<kJ$. Costs use the actual log-plus weights divided by $h$. All label weights are at most $4M_1$. The shift coefficient has $\log(24M)<16M_1$. The bound $h>F_{\rm AAC}$ thus suffices for its coefficient condition too.

Take the first ten pair divisors with the exponent and cap of the respective contact proof. Use $t_0$ to exponent $g_0=N_0-2R^2+1$ at step two, where
$$ N_0=R^4/c,\quad w=\log(t_0)/h,\quad
 \text{cap}=N_0(w-c)+4R^2 . $$
Here $8/9<w\le2$. Slack is at least $R^4-10R^2>1$. At step three use the positive signed product of $T,S$ to exponent $K=R^{80}/c$, with cap $K(w_T+w_S)-1$. Pad by unit positions to ten. Since $16M_1<k$ these slacks suffice, and all degrees and positive divisor sizes satisfy the same input checks as R6/main.md. These data precede the choice of **one** prime $p>k$ for all three steps. The test for the separate exact integer case $T=4$ shares no information with this prime.

## 4. Which factors need a moment test

Let $\mathcal A$ be the discrepancy space, $N_i$ the null spaces and $\mathcal D_l$ the multiplier spaces of normalized degree at most $l$, with $P=p^{n-1}$. The first step supplies a nonzero ordinary
$$
 B_0\in(N_1+\mathcal A)\mathcal D_R,\quad \deg B_0<R .
$$
Use the localized family of R6/main.md §5 at step two, with ordinary cutoff $R^{32}$, representation bound $k/2$ and witness degree $N_0$. A through-point factor $C$ of its gcd divides $B_0$ and every ordinary polynomial in $(N_1+\mathcal A)\mathcal D_{k/2}$ of degree at most $R^{32}$, by using witness 1. We prove $\deg_S C\le D$.

* At length 18 use R6/main.md §§1–3 with rate 3 through **existence** of the generic lift. The larger ambient $R$ is permissible since all the support inequalities remain true, $p>R^{100}$, and the generic-lift argument can also be applied with its original smaller cutoff. Use $A=2^{200}$, $a=\lfloor4281A/10^7\rfloor$, $r=A/2^{32}$, $\Delta_0=A/2^{40}$, $s=3(a-r-40-34\Delta_0)$, $w_i=1+26i$, $d_0=\lceil(2+26\cdot.89\cdot70/51)A\rceil$.
* At length 22 use **contact22.md** with its stated $s,w_i,d_0$.
* In both cases apply **nef.md**, with no use of the old concluding degree determinant. A factor independent of $S$ already has degree zero in $S$. A linear factor automatically fits. The new degree calculation is $D=\lfloor3d_0^n/(s^n\prod w_i)\rfloor$.

The through-point condition and $p\nmid t_0$ imply $C(i,Y)\ne0$ as a polynomial for the shift $i$ of §2. Write
$$
 C(X,Y)=\sum_{j=0}^D\lambda_j Y^j+(X-i)A_C(X,Y).
$$
We only know $\deg A_C<R$, which is sufficient. Some moment row $L_i'$ (row index denoted $r'$ below) is nonzero at evaluation by $p\nmid\Delta$. Using powered labels denoted by upright capitals gives the identity modulo powered base discrepancies
$$
 L_i'=\sum_j\lambda_j\mathsf V_{r'+j}
 =\mathsf UY^{r'}C+\mathsf T_0\Big(\sum_j\lambda_j\mathsf W_{r'+j}-\mathsf UY^{r'}A_C\Big).
$$
Here $\mathsf T_0$ denotes the label of $t_0$. The full multiplicity argument of R6/shift.md §3 now gives
$$
          (B_0/C^{m_C})(L_i')^{N_0}\in N_2 .
$$
At least $m_C$ copies of $C$ restore $B_0$ with its representation. Otherwise at least $g_0$ divisor powers occur, or a discrepancy occurs. The multiplier bound must now be enlarged to **$5R^2+(2R+1)N_0<k/2$**, because $A_C$ can have high total degree. Cost is at most $2R+N_0(w-2c)$ and total degree below $R+N_0$. The witness $(L_i')^{N_0}$ removes $C$ from the gcd, a contradiction.

## 5. End of the argument

Thus no through-point factor remains. Apply R6/main.md §5 with $j_*=R^{14}/c$, $\delta=R^{-4}$ and the above $K$. Project to the coordinate of larger weight, at least one. This **last** projection is independent of the order used in §2. The univariate degree is $\le R^{64}$ and the earlier witness product with the away factor costs less than $R^9/c$. We have $j_*\delta>R^9/c+1$, $j_*(R^{64}+R)<K$ and $k/2+(R+1)N_0+2R^{64}+4K<k$. The geometric-series remainder evaluates nontrivially in the last null space, which is impossible.

The integer ceiling on $\log_2 F_{\rm AAC}$ plus two has bit length 232 or 216 respectively, with $\log_2 k=426000050684+204800$. These checks and §1 are in **budget.py**. The exact first-contact integration and integer checks do not verify the imported arithmetic theorems or certify the proof as a whole. The parameter $71+4D$ remains extremely large and the cubic branch of the imported proof retains its separate $2^{210}$ guard.
