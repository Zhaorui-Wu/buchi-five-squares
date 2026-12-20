# Translations preserving all five marks

This paper argument combines **amp.md** with the one-direction argument in **projected-curve.md** and **n18-adaptation.md**. It changes both the derivative allowance and the first elimination in that argument. The conclusion, conditional on the same prior inputs, is
$$ H<T_3(943). $$
The numerical inequalities are in **log_shift_check.py**. The argument needs the length 18 contact certificate of **amp_check.py** and the weighted determinant and contraction proofs of §§4–5 of **projected-curve.md**. No end-to-end verification is claimed.

## 1. Notation and aim

Use the original coordinate order $(T,S)$ in the contact calculation, $M_i=T+iS+i^2$, $Y_i^2=M_i(T,S)$, $Y_4=H$, $h=\log H$, $r=\log Y_0/h$. We use the same symbols for Witt variables when writing a formal identity. Let $K=\overline{\mathbb F}_p$, $n=18$, $P=p^{17}$, $A=2^{200}$, $R=2^{1104}$, with $p>k\ge R^{14}$. Slot $j$ has raw weight $p^j$ and energy $jp^j$. A normalized degree or order is a raw weight divided by $P$. Write $\mathcal D_a$ for the scalar polynomials of normalized degree at most $a$. Costs use the integer logarithmic heights divided by $h$ as in **components.md**.

Use the nonzero $f$ of §1 of **amp.md** with $q=25.5$, $L=10.21$, $\sigma=.800514$. Thus its raw weight and energy are bounded by $2AP$ and $(70/51)AP$, respectively. Its minimum $T$-weight is $(L/q)AP$ or more. The contact divisibility holds for $M_i=G^2Q$ with arbitrary Witt $Q$ by the unit and density argument of **prior/main.md**. Introduce the following integer orders
$$
 a=\lfloor4281A/10^7\rfloor,\qquad
 \Delta=\lfloor405A/10^6\rfloor,\qquad
 \mu=\lfloor23A/10^6\rfloor .
$$
Here $a$ is a derivative bound only. Use the first ten divisors of **components.md** at the **higher** common exponent
$$ b=\lfloor\sigma A\rfloor-20. $$
Keep the same cap $b\sum_\nu w_{u_\nu}-1$. Enlarge the excluded integer by $\prod_i Y_i$, adding at most $5h$ to its logarithmic height. This ensures that every mark is a unit at evaluation. The budget $kJ$ permits this increase.

We will show that there is one fixed ordinary polynomial $\mathcal U$ in the two powered base slots, nonzero at evaluation, of degree below $A$, such that
$$ \mathcal U D_I f\in N_1\mathcal D_{2A}\qquad
       (\operatorname{wt} I\le aP). \tag{1} $$
Thus ordinary derivatives can be used in elimination first. The factor $\mathcal U$ need be applied just once to a resulting identity.

## 2. Proof of (1)

Set $W_t=\prod_{i\ne t} M_i$ for $t=0,1$, using Witt multiplication. With two independent Witt increments $\xi,\zeta$ form
$$
 T'=T-W_1\zeta,\qquad S'=S+W_0\xi+W_1\zeta.
$$
For each index $i$ the expression $M_i(T',S')$ is $M_i$ times a polynomial Witt vector. Indeed its increment is $i W_0\xi+(i-1)W_1\zeta$. If a coefficient is nonzero its accompanying $W_t$ contains $M_i$ as an explicit factor.

Every coefficient of $f(T',S')$ of increment weight $\le aP$ belongs to $N_1$. First check the cost. Give increments weight $-3p^j$ at slot $j$ just for this check, and the original slots their ordinary raw weights. Every term of a substituted slot $j$ has resulting weight at most $p^j$ because each $W_t$ has degree at most 4. This follows by joint homogeneity of Witt addition and separate homogeneity of multiplication. Consequently a coefficient at increment weight $w$ has raw degree at most $2AP+3w$. Its minimum raw $T$-degree is still at least $(L/q)AP$ since $T'=T(1-(W_1/T)\zeta)$ with the indicated product omitting $T$. The other substitutions use polynomial expressions. Hence the cost of the coefficient is at most
$$ 4A-2(1-r)(L/q)A+6a . $$
Because $2L/q\ge\sigma$, the difference of $b(4+r)$ and this upper bound is smallest at $r=1$. There $5b-4A-6a\ge20$ by the integer check. The pair assignment issue at 2 costs at most $12b/h<1$.

For the discrepancy check, substitute $M_i=G_i^2 Q_i+\Theta_i$ at the chosen mark. Scale the discrepancy alone by $[G_{i0}]^{20}$, with brackets denoting Teichmüller representatives. This scalar is $G_i^2$ times a polynomial Witt vector by the nilpotence argument of **prior/main.md**. The translated mark remains a multiple of $G_i^2$. Thus after scaling, the full resulting polynomial is divisible by $G_{i0}^{\lceil\sigma AP\rceil}$ independently of $\xi,\zeta$. Removing the scaling costs at most $20P$ for terms of discrepancy weight $<P$. Do this at both marks of a pair as in §3 of **prior/main.md** to get the factor $(G_{i0}G_{j0})^{bP}$. The normalized degree before substituting the marks is at most $2A+3a<3A$. Substituting and restoring the mark equations costs a factor at most nine as in **prior/null-transfer.md**. This proves the first-step membership of the translated coefficients.

To restore ordinary Witt derivatives, invert the increment map in the ring where the base marks are invertible. For desired ordinary increments $U,V$ set
$$
 \zeta=-U/W_1,\qquad \xi=(U+V)/W_0 .
$$
These expressions are homogeneous in the increments with raw weight $p^j$ in slot $j$. Inverting a Witt vector $W$ uses the finite expansion
$$
 W^{-1}=\sum_{s=0}^{n-1}(-1)^s [W_0^{\rm base}]^{-s-1}
                (W-[W_0^{\rm base}])^s ,
$$
where $W_0^{\rm base}$ means the base slot of $W$. The inverse increment in slot $j$ has denominator dividing $(W_0^{\rm base})^{np^j}$ and numerator degree in the original variables at most $4np^j$ after clearing to that denominator. Indeed the $s$-th summand before common scaling has numerator degree at most $4s p^j$, and homogeneity of addition gives the same bound with $n$ in place of $s$ after common scaling. This is also the inverse calculation in **prior/energy.md**.

Define the ordinary polynomial, written here on raw base variables,
$$ \mathcal U=\bigg(\prod_{i=0}^4 (T_0+iS_0+i^2)\bigg)^{naP}. $$
Since the five base forms have prime-field coefficients, it is a polynomial of ordinary degree $5na<A$ in the powered slots. If the substituted increment monomial has weight $w\le aP$, the total denominator exponent at **each** base mark is at most $nw\le naP$. Hence $\mathcal U$ clears all denominators. After multiplication, the remaining coefficient factors have normalized degree at most $4na+5na<2A$ by the preceding bounds. Extract the chosen ordinary increment coefficient after substitution. The result is precisely (1), first as a rational identity and then as a polynomial identity by injectivity of localization. No divisor is inverted in the null-space argument.

## 3. The first projection with an energy bound

Use the support-existence step of **n18-adaptation.md** only. With $\Delta_0=\lceil A/2^{40}\rceil$, the ideal of all ordinary Witt derivatives of $f$ of weights at most $34\Delta_0P$ contains a nonzero polynomial free of the 17 positive slots of the second vector. In fact apply **PrimeIsAlgClosedCondition_5** from §2 of **amp.md** directly to the two vectors with $\gamma=\Gamma$, $\delta=\Delta_0$, $e=e_0$. Homogeneity is not needed in that statement. Interchange the vectors if necessary to make the partial in the second variable of the surviving curve nonzero, as in **projected-curve.md**. This only renames the variables in this elimination calculation and does not change the contact check. Write $Z_i$ for the 17 positive slots to be removed, and $B$ for the remaining 19 raw slots.

Consequently the list of those derivatives, in $K[B,Z]$, has no common zero over an algebraic closure of $K(B)$ in the variables $Z$. Each derivative has raw degree at most $2AP$ and energy at most $(70/51)AP$. Indeed no slot substitution in Witt addition increases energy and coefficient extraction only drops nonnegative terms in these weight counts.

For the determinant of §4 of **projected-curve.md** use instead the weights
$$
 \omega_i=(1+21i)p^i,\qquad
 d_0=\lceil(2+21\cdot70/51)A\rceil,\qquad
 l_0=\operatorname{lcm}_{1\le i\le17}(1+21i),\qquad
 g=l_0(\lfloor d_0/l_0\rfloor+1).
$$
Use weight $\omega_i$ for both vectors in slot $i$, including $\omega_0=1$ for base slots. Every derivative above has this weighted degree at most $d_0P$. A vertical translation in the $Z_i$ is Witt addition in the positive slots. Its coordinate of index $i$ is $Z_i+\xi_i$ plus terms of ordinary raw weight $p^i$ using only indices strictly below $i$. Hence the latter terms have $\omega$-weight strictly below $\omega_i$. This is sufficient for all leading-weight arguments in the determinant proof.

Choose 18 generic $K$-linear combinations $H_0,\ldots,H_{17}$ of the derivative list. Take
$$ a_i=gP/\omega_i,\qquad N=\prod_{i=1}^{17}a_i . $$
These are positive integers. The deformation equations are $\xi_i^{a_i}+tH_i(Z\oplus\xi)=0$, of leading weights $gP>d_0P$. As in **projected-curve.md**, §4, the quotient is free in the box of exponents $<a_i$. The leading coefficient in $t$ of the determinant of multiplication by $H_0(Z\oplus\xi)$ is nonzero and independent of $Z$. Here the coefficient field in the graph and valuation argument is $\overline{K(B)}$. The same proof applies because the limiting projective vector is given by the powers $\zeta_i^{a_i}$ of common weight $gP$, and the lower terms of the translations have strictly smaller $\omega$-weight. The coefficient is already a polynomial in $K[B]$ because the determinant uses only monic reductions and the combinations have coefficients in $K$.

Take as low rows those with **ordinary raw weight** at most $\Delta P$. They fit in the box since $g>(1+21i)\Delta$ for every $i$. Their number $\rho$ satisfies
$$
 \rho\ge\frac{(\Delta P)^{17}}{17!\prod_{i=1}^{17}p^i},\qquad
 N/\rho\le
 \frac{17!}{\prod_{i=1}^{17}(1+21i)}(g/\Delta)^{17}.
$$
This uses the same simplex covering by unit cells. By the last-reduction argument of §5 of **projected-curve.md**, the determinant coefficient lies in the $\rho$-th power of the ideal of low increment coefficients of the $H_j$. That argument uses only that a submonomial of a low monomial is low. The degree accounting still uses $\omega$ throughout, assigning each low coefficient of exponent $\alpha$ its available degree $d_0P-\sum_i\omega_i\alpha_i$. Replacing a leading power of weight $gP$ cannot increase the total degree. Thus the determinant expansion has product degree at most $Nd_0P$.

Homogenize the coefficient and the ideal generators to these available bounds, adding one variable of weight one. Then the homogenized coefficient belongs to the $\rho$-th power of the homogeneous ideal and is supported on $B$ and the homogenizing variable. Apply **PrimeIsAlgClosedCondition_6** as in **amp.md**, §2, now in $36+1$ variables with degree parameter $\lceil Nd_0P/\rho\rceil$. This gives a nonzero element in the ideal with the same support and degree at most $39\lceil Nd_0P/\rho\rceil$. Take a nonzero homogeneous component, retaining the corresponding homogeneous parts of the multipliers. Dehomogenizing gives a nonzero element because the removed variable has weight one and the component has fixed degree. As $\omega_i\ge p^i$, the ordinary normalized degree and all multiplier degrees are bounded by
$$
 e=39\left\lceil
 \frac{d_0\,17!}{\prod_{i=1}^{17}(1+21i)}(g/\Delta)^{17}
 \right\rceil .
$$
Each low coefficient is a combination of ordinary derivatives of $f$ of orders at most $34\Delta_0+\Delta$, by iterating Witt translations. These combinations have scalar coefficients because the translation law is independent of the starting variables.

## 4. Individual factor cutoff

Use a fixed ordinary eliminant $B_{\rm old}$ of **amp.md** before applying (1). Its normalized degree and multiplier bound are $<R/2$, and the largest derivative order needed is $68\Delta_0+\Delta_1+2$ with $\Delta_1$ as in that note. Put
$$ B_0=\mathcal U B_{\rm old}. $$
By (1) it has a representation in $N_1\mathcal D_R$, and its degree is below $R$. This is the starting element in the bounded local projection and moment test.

Suppose an irreducible factor $C$ of $B_0$ through the target divides every ordinary relation in $N_1\mathcal D_{k/2}$ of degree at most $R^{32}$. Since $\mathcal U$ is nonzero at the target, $C$ divides $B_{\rm old}$ with the same multiplicity. The first projection in §3 supplies exactly the input needed for the second-vector base residue extraction in §2 of **projected-curve.md**, with degree and multiplier bound $e$. Its extraction costs at most 1. If an ordinary coefficient has multiplicity $l\le\mu$ along $C$, apply the Hasse step there. The order after the step is at most $34\Delta_0+\Delta+1+l$.

Follow §§3–6 of **projected-curve.md** with the length 18 changes in **n18-adaptation.md**. In that proof the subsequent vertical, truncated base, low-coefficient and residue steps use at most 36 more in normalized derivative order. The numerical bounds
$$
 19e\,16!(e+1)^{16}<R^{10},\qquad
 22e\,17!(e+1)^{17}+R<R^{11}
$$
are verified by the script. In the identity of its §6 use $B_{\rm old}$ for the ordinary relation carrying the full power of $C$. Its own derivative budget needs one extra unit. All orders fit because
$$
 34\Delta_0+\Delta+1+\mu+36\le a,\qquad
 68\Delta_0+\Delta_1+3\le a .
$$
The resulting ordinary polynomial $Q$ is nonzero modulo $C$. Its degree and multiplier bound in the derivative ideal are below $R^{13}$. Until this point we have used polynomial identities only. Now (1) gives $\mathcal U Q\in N_1\mathcal D_{R^{13}+2A}$. Its degree is below $R^{32}$ and $R^{13}+2A<k/2$. This contradicts the defining property of $C$, since $C\nmid\mathcal U$.

Every ordinary coefficient of the first projection after base residue extraction is therefore divisible by $C^{\mu+1}$. At least one is nonzero. Consequently every surviving individual factor satisfies
$$ \deg C\le D=\lfloor e/(\mu+1)\rfloor . $$
The calculation gives 227 bits for $D$.


## 5. Three steps

Take the three-step construction of **components.md** using §1 above for its first step and the new $B_0$ of §4. For the localized family $\mathcal Q$ enlarge the ordinary degree cutoff to $R^{32}$. The other parameters are
$$
 B=2^{228},\quad c=B^{-2^{422}},\quad W=R/c,\quad k=W^{40},
 \quad M=8(D+2)^2,\quad J=16Mh.
$$
Keep $N=W^6$, $g=N-2R^2+1$, $j_*=W^{16}$ and $K=W^{24}$ in the notation of **components.md**. The localized witness bound is $W^7$ and the extra exclusion factor in §1 is present. Every irreducible factor of $\gcd\mathcal Q$ through the point satisfies the hypothesis of §4, since the family includes all the specified nonzero ordinary relations with witness 1. Thus each has degree at most $D$. The moment rows of §5 of **components.md** exclude every such factor using $B_0\in N_1\mathcal D_R$. No bound on the sum of these degrees is needed.

The local projection still uses at most $R+1$ witnesses. With the enlarged ordinary cutoff its multiplier parameter and univariate degree are at most $k/2+(R+1)W^7+2R^{64}$ and $R^{64}$ respectively. The product of witnesses times the factors away from the target has degree and cost below $W^{12}$ as in **components.md**. The geometric-series test still fits since $W>R^{10}$, so $j_*(R^{64}+R)<K$ and $j_*R^{-4}>W^{12}+1$. All last-step degree bounds are below $k$. This is the contradiction in §3 of that note.

Finally take $n=18$, $s=3$, label count $44+(2D+1)(2D+2)$, and $k$ as just specified. The integer estimate in **log_shift_check.py** gives $t=943$ by the formula of §7 of **components.md**. It checks $2^t>228\cdot2^{426}+2$, so $H\ge T_3(t)$ supplies the required prime and the moving-curve estimate. This completes the paper deduction.
