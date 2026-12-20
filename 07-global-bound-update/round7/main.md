# A common-prime test with directions and isolated curves

Working paper, 20 December 2026. This is a proposed deduction on the paper inputs below. It has not undergone independent verification of the full chain. It gives a stronger necessary condition at a two-exponential threshold and a separate three-exponential candidate. **The unrestricted two-exponential bound remains open in this approach.**

## 1. Statements

Write $T_0(t)=t$, $T_{j+1}(t)=2^{T_j(t)}$, $Y_i^2=T+iS+i^2=M_i$, $0\le i\le4$, $H=\max_i|Y_i|$, $h=\log H$, with natural logs unless specified. The coordinates and roots are integers. Omit the windows $Y_i^2=(v+i)^2$ with $v$ integral. Replace roots by absolute values and orient the window with $Y_4=H$. Use
$$
 R=2^{1104},\quad B=2^{190},\quad
 D=1500817361548655254536905144482021033383991463864258455627<B .
$$
The two assertions have **different prime inputs**.

1. Suppose $H\ge T_2(1418269632430524384045170)$. There is a surviving geometrically irreducible plane curve $C$ over $\overline{\mathbb F}_p$ through the reduced pair for the test below. It is singular, has $3\le d=\deg C\le D$, satisfies the triangular support and tangent inequalities below and occurs at a nonsingular solution of one of the integer systems of **rigidity.md**. In addition it avoids **every** infinity direction
$$
 a(T+S)+b(T+4S)=0,\quad 0\le a,b\le R^{100},\quad \gcd(a,b)=1 .
$$
This includes $T+iS=0$ for $1\le i\le4$. If $d\le100$ there must be an absolutely irreducible primitive $P_0\in\mathbb Z[T,S]$ of degree $d$ with
$$
 P_0(T,S)=0,\quad \log\|P_0\|_1\le100^{280000},\quad
 \overline{P_0}\ \text{proportional to } C .
$$
Its highest homogeneous part is a scalar times a power of **one** irreducible binary form over $\mathbb Q$. This need not be a linear form. The $d>100$ case requires no such $P_0$. Neither of these alternatives has been shown impossible.
2. With the additional moving-curve input (A) of **round6/previous/baseline/prior/moving_avoidance.md**, our global candidate is
$$
                       H<T_3(452).
$$
This argument dispenses with the first-null gcd assumption and the moment labels. It still pays for an exponentially large family of candidate curves. It is a three-level estimate in the same numerical convention as **round6/main.md**.

Both arguments assume the prime criterion of **round6/previous/baseline/prior/criterion_budget.md** with its integer majorant, the null dictionary there, and the contact, projection and geometric arguments cited explicitly below. All external inputs to (A), including the effective Siegel, boundary and Runge inputs, are inherited only where (A) is used. **directions.md** also gives independent conditional results with two null steps. Those hypotheses are never assumed in this file.

## 2. Arithmetic data before choosing the prime

Assume the reverse height inequality for the assertion in question. The elementary reductions in **round6/previous/baseline/components.md** apply, in particular $TS\ne0$, $H^2/6\le\max(|T|,|S|)\le H^2$, $H^2/9\le M_i\le H^2$ for $i\ge1$ and the five roots are nonzero. Dispose of $T=4$ by the separate test **lines.md** §3. It uses $n=2$ and only this exact integer specialization. Hereafter $T\ge H/4$ by §2 there. Also $|S|\ge H/4$. Indeed otherwise $T=H^2-4S-16$ gives $Y_0>H/2$ and $|Y_1^2-Y_0^2|=|S+1|<H/2$, forcing $S=-1$. Then $Y_2^2-Y_0^2=2$ is impossible.

Use length $18$, depth five, $P=p^{17}$ and 67 labels, consisting of the 42 labels of **round6/previous/baseline/components.md** and the 25 additional labels of **round6/flow.md**. All their equations are retained. Take $J=kh$. For assertion 1 put $k=R^{700}$ and use the list in **rigidity.md** with parameter $b=100$ to make the product $M_*$ in **exclusion.md** §5. For assertion 2 take $k=B^{11B^2}>R^{700}$ and the same construction with $b=B$. These choices use no information about the selected prime. In the first case
$$ \log |M_*|\le100^{230000}h<k^2h/4 $$
by $100^3<2^{20}$. In the second case $\log |M_*|\le B^{20B^2} h<k^2h/4$. The product omits exact zero evaluations. It does not require a lift of every finite-field curve.

Here are the other inputs for the final divisor. Start $U$ as the product of all $aM_1+bM_4$ on the primitive grid in §1. These give at least $R^{200}/4$ and at most $2R^{200}$ distinct directions by **directions.md** §5 with the grid size replaced by $R^{100}$. Their determinants have absolute value at most $3R^{200}<p$. Each factor is positive and at least $H^2/9$.


For assertion 1 only, search in principle among the primitive absolutely irreducible integer polynomials of degree from 1 to 100 and log coefficient sum at most $L_0=100^{280000}$ for one vanishing at the integer pair. Such a polynomial $P_0$ is unique up to sign if it exists. Indeed a univariate one must be linear with its integer root of absolute value at most $\exp(L_0)$, impossible since both coordinates are large. Two distinct bivariate ones have a nonzero resultant eliminating $S$ and a nonzero one eliminating $T$, with log sum norm at most $\log(200!)+200L_0$ each. The integer root bounds are contradictory. Existence suffices here and the search is never run.

If $P_0$ exists and its highest form has two distinct irreducible factors over $\mathbb Q$, take two such primitive factors $A_1,A_2$ of degrees $a_1,a_2$. Each has log coefficient sum below $2L_0$ by the univariate Mahler argument in **exclusion.md** §4 after dehomogenizing (a factor equal to the homogenizing variable is harmless). For at least one $i$,
$$ |A_i(T,S)|\ge H^{2a_i}\exp(-1000 L_0). $$
In fact put the larger coordinate in the denominator and dehomogenize there. At the ratio of absolute value at most one, the two resulting coprime integer polynomials cannot both have absolute value below $\exp(-900L_0)$. Use the Sylvester adjugate identity for their nonzero integer resultant, whose two multipliers have sum norms below $\exp(500 L_0)$ by minors of size at most 200. A constant dehomogenization works directly. Restoring the scale loses at most $100\log6$. Multiply $U$ by the selected $A_i$ with the sign making its value positive. In this case put the nonzero leading coefficients of $A_i$ and its cofactor in $P_{0,\rm top}$, for a fixed monomial order, in the prime exclusion as well. The cofactor is integral by Gauss's lemma. This ensures the shared direction survives reduction. The added factor is chosen before the prime. In all other cases leave $U$ unchanged.

Write $m=\deg U<R^{201}$, $s=M_2$. Set
$$ v=R^3,\quad q=R^{602},\quad D_f=U^v s^q,\quad d_f=mv+q<2R^{602}. $$
Use $D_f$ itself, to exponent one, with cost cap $\log D_f(T,S)/h-1$. This last divisor is positive. Set $L_0=0$ in the second assertion for estimates below. We have
$$
 \log\|D_f\|_1\le R^{604}+2vL_0,\qquad
 2d_f-1<\log D_f(T,S)/h\le 2d_f+(R^{604}+2vL_0)/h .
$$
For the lower estimate the loss before dividing by $h$ is at most $d_f\log9+1000vL_0<h$. The upper estimate uses the sum norm and $|T|,|S|\le H^2$. The coefficient condition $F_{\rm AAC}\log\|D_f\|_1\le J$ follows from §6. Its evaluation has log size below $J/4$.

For the exclusion integer take the product of $M_*$, $TS$, $\prod_i Y_i$, $s^2-4$, $S^2-4T$, $U(T,S)$ and the optional coefficients above. All are nonzero. The discriminant would vanish only for consecutive squares and $s$ is an integer square. One can additionally include the fixed elliptic exclusions of **boundary.md** §4 and **cover_geometry.md** §5 for the separate geometric supplement. Their combined log bound is below $R^{13}$ by those estimates. Every extra term together costs less than $k^2 h/4$ in log size. Thus the required bound $kJ$ holds. We use the same prime in all five steps, including in the final projection.

## 3. The first four steps

The following specifications refer to **round6/** and its subdirectories. Use the first step of **round6/main.md** §§1–3 with $A=2^{200}$, rate $3$, the ten pair divisors and its exponent and cap. Denote the base coordinates raised to $P$ in the ordinary polynomial ring by $T,S$ as well. We obtain
$$
 0\ne B_0\in (N_1+\mathcal A)\mathcal D_R,\qquad \deg B_0<R .
$$
The degree result there applies to any irreducible through-point factor of $B_0$ dividing every ordinary polynomial of degree at most $R^{32}$ in $(N_1+\mathcal A)\mathcal D_{k/2}$. It gives $d\le D$ by the generic lift and the two-rate determinant. There is no use of §§4–5 of that paper for these conclusions.

For steps two and three use the two coordinate tests of **round6/previous/baseline/pencils.md** §§2–3 with the enlarged cutoffs in **round6/previous/vertical.md** §8. The center list is empty and there is no moment test. Order the coordinates by descending absolute value as $X,Y$ and their weights as $\alpha,\beta$. Both weights exceed $1/2$. The two positive signed coordinate divisors have exponent $(R^{92}-R)R^{90}$ and cap exponent times their respective weight minus one. Take $\epsilon=R^{-82}$, $\delta_1=R^{-75}$ and strip bound $R^{94}$. For the fourth step use the ten pair divisors and exponent $(R^{52}-R)(R^{48}-16)$ of **vertical.md** §7 with its stated cap. For its two-slot argument put $\pi=P/p=p^{16}$. Only the first two slots are used before raising to $\pi$, which makes their normalized degrees and discrepancy powers identical to the length-17 calculation. In particular a discrepancy monomial of weight at least $p$ has weight at least $P$ after powering.

The powers used in the coordinate and fourth steps restore $B_0$ by multiplication. The allowance for $N_1+\mathcal A$ in place of $N_1$ is valid because both spaces are available at each restoration. None of these steps differentiates a null membership. The bounds $R^{190}$ for the coordinate relations and $R^{185}$ for the ordinary fourth-step obstruction of **vertical.md** fit the next projection. The one-direction refinement uses the same bounds by **round6/geometry/tangent.md**. All steps use degree and exponent below $k$, and the earlier fixed integer polynomials satisfy their original input bounds. Padding with units to ten positions is understood. Slack one in cost units gives $h/J=1/k$ exactly.


## 4. A single final projection also removes the directions

At this prime take the family of nonzero ordinary polynomials of degree at most $R^{300}$ in $(N_4+\mathcal A)\mathcal D_{k/2}$. Witness one suffices. The family contains $B_0$. Obtain its gcd $G$ from at most $R+1$ members by minimizing the multiplicities of the factors of $B_0$ separately, as in **round6/previous/baseline/components.md** §6. Thus $\deg G\le R$. Let $G=W L$ where $W$ is the product away from the evaluated point $z_*$ and $L$ the full product of through-point factors, retaining multiplicities. Use coordinates $s,S$, so Sylvester projection after dividing this ordinary family by $G$ and restoring it gives
$$
 W L B_1(s)\in (N_4+\mathcal A)\mathcal D_{k/2+3R^{600}},\qquad
 0\ne B_1,\quad b_1=\deg B_1\le R^{600}.
$$
The division is performed only in the polynomial ring to compute the ordinary identity, before replacing the multiplied-back family by the original memberships.

Suppose every irreducible factor of $L$ meets $U^h=0$ on the line at infinity, where $U^h$ is the degree-$m$ homogenization. Let $d_L=\deg L,w=\deg W$ and $j=w+2$. When $d_L>0$ apply **directions.md** §1, replacing 4 by $m$. Its local argument only uses that $U^h$ vanishes at the selected points. With $a_0=(R+1)d_L\le v$ this gives $A(z_*)\ne0$ and
$$
 U^v A=L Q_1+E_1,\qquad
 \deg A\le a_0-j,\quad \deg E_1\le mv-j,\quad \deg(LQ_1)\le mv+a_0-j.
$$
When $L=1$, use $A=1,Q_1=U^v,E_1=0$ and $a_0=0$ instead. Divide $s^q=B_1 Q_2+E_2$ with $\deg E_2<b_1$ or $E_2=0$. Form
$$
 F=W(D_f A-L B_1Q_1 Q_2)=W(s^q E_1+LQ_1 E_2).
$$
Its degree is at most $d_f-2$, since $q>b_1+a_0+w+2$. Thus its cost is at most $2d_f-4$ and fits the cap. The first expression proves membership at depth five, since the multipliers have degrees below $k/2+3R^{600}+4R^{602}<k$. But $WL B_1$ evaluates to zero by the previous membership, and $W D_f A$ evaluates to a nonzero value by the exclusions and construction. This contradicts prime vanishing.

Consequently there is an irreducible factor $C$ of $L$ avoiding every infinity direction cut by $U^h$. **This replaces the last separation step** of **vertical.md** §8. In that earlier deduction nonseparation was needed for the low-weight exception $\beta\le R^{-2}$, already impossible here. All constructions producing a relation nonzero modulo the surviving $C$ in the first four steps apply unchanged.

## 5. Applying rigidity to this very factor

Since $N_1\subseteq N_4$ and $C\mid B_0$, the degree bound of §3 gives $d\le D$. By the two strip arguments and $\beta>R^{-2}$, the support in $X,Y$ has pure terms $X^u,Y^d$, $1\le u\le d$, and all its exponents obey $di+uj\le ud$, with $|u\alpha-d\beta|\le R^{-75}$. If $S$ is larger and $u<d$, ignore the infinite part of mark zero. The sum $s_*$ of the retained mark degrees is then $4d+u$, and otherwise it is $5d$. In either case $s_*>4d$ and $|s_*-(4+\log(Y_0)/h)d|\le2R^{-75}$ by **vertical.md** §2.

Apply **lines.md** §1 for $d=1$. For $d\ge2$ the fourth step forces the tangent inequality of **round6/geometry/tangent.md**, including the affine consequence (2) used in **rigidity.md**. At any active affine mark its tangent order is $n_{i,z}-h_z$ by differentiation, as $p>d$. The conic calculation of **round6/geometry/tangent-consequences.md** excludes $d=2$. The genus formula and the tangent inequality exclude all smooth plane curves with $d\ge3$. This gives the geometric conclusions in assertion 1. The systems of **rigidity.md** with $B=2^{190}$ capture every remaining curve. This statement of isolation does not require excluding their integer product.

For assertion 1 when $d\le100$, the smaller list also captures this curve. Since $p$ avoids its product, **exclusion.md** §5 gives the polynomial $P_0$ in §1. The uniqueness argument of §2 shows it is the very one used to choose the optional direction. Two distinct rational irreducible factors of the top form would therefore give an infinity point of $C$ on $U^h=0$, impossible by §4. This proves the small-degree alternative.

For assertion 2 the full list product was excluded. The use of (A) in **exclusion.md** rules out even the exact integer relations, since $h>B^{2^{422}}$. This leaves no possible $C$. The contradiction gives the stated candidate bound.

## 6. Numerical implications

Use **budget.py** and the logarithmic ceilings of **round6/budget.py**. With $a=67,n=18,s=5$ and $\log_2 k=772800$ the ceiling on $\log_2 F_{\rm AAC}$ plus two is $1418269632430524374045170$. In assertion 1 add $10^7$ to the argument of $T_2$, so that $h/F_{\rm AAC}>2^{10000000}$, enough for the optional divisor coefficients in §2. Also $h>100^{440000}$ and $h>R^{1000}$. In assertion 2 use $\log_2 k=2090\cdot2^{380}$. The ceiling plus two has bit length 452. Thus $H\ge T_3(452)$ gives $h>F_{\rm AAC}$ and $\log_2 h>2^{452}-1>190\cdot2^{422}$. All displayed size estimates and the separate $T=4$ threshold follow. The scripts check integer inequalities and small algebraic calculations only. They do not check the prime theorem, the null identities or the geometry of the proof.
