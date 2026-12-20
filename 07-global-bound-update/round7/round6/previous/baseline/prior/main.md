# A proposed explicit bound from five simultaneous contacts

Research note, 20 December 2026. This is a paper deduction using external results. Its application to the five-square problem has not been formalized or independently certified end to end.

## 1. Statement and inputs

Let $T_0(t)=t,\ T_{j+1}(t)=2^{T_j(t)}$. Consider five nonnegative integers $Y_i$, $0\le i\le4$, satisfying $Y_i^2=T+iS+i^2$ for $T,S\in\mathbb Z$. Exclude the windows $Y_i^2=(m+i)^2$ with $m\in\mathbb Z$. Write $H=\max Y_i$.

The proposed bound is
$$ H<T_3(2696)<T_4(12). $$
The direct specialization of the published code's elimination argument gives the fallback $H<T_3(4148)$. The first displayed number also uses a modified elimination argument in this package. Both bounds require the same contact and arithmetic steps. A second contact proof is also included. The inputs are as follows.

* The paper geometry and effective curve estimates in the supplied v30 package, with the dependencies specified in **moving_avoidance.md**. This includes the effective Siegel input, the rational boundary analysis, G7 and G8b.
* The integer prime-vanishing criterion of the [AAC project, revision 91ea0fd9](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod), in the exact form unpacked in **criterion_budget.md** and **null-transfer.md**. We use the internal theorem named there, without invoking a general surface height inequality.
* [O] OpenAI, [Vojta's conjecture and strong Bombieri–Lang, 11 December 2026, TeX](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex), inspected SHA-256 b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a. We use elementary Witt-coordinate identities and adapt the scaling and lattice arguments at lines 3144–3187, 3340–3381, and 3566–3628. No asymptotic selection of a “sufficiently large” height or prime is needed in the application below.

Take $n=17$, $R=2^\ell$, $k=R^{2^{422}}$, $c=R^{-3\cdot2^{420}}$, $M=R^2$, $a=10R^2$. In the table $\sigma$ is the required contact exponent in units of $D$. The last three columns are alternative values of $\ell$, from the three elimination proofs in §4.

| Dimension proof | $A$ | $q$ | $L$ | $\sigma$ | direct | partial | using energy |
|---|---:|---:|---:|---:|---:|---:|---:|
| **pairs.md**, integer interval certificate | $2^{28}$ | 26 | 10.41 | .80001 | 1830 | 1216 | 1104 |
| **contacts17.md**, analytic moments | $2^{29}$ | 85 | 34 | .800005 | 1879 | 1249 | 1122 |

Each row can be used independently with any one of its three columns. The two proofs share the interpolation idea. The analytic option avoids the polygon integration. The shortest bound uses the first row with the energy argument. The second row with the direct proof gives $H<T_3(4246)$.

All logarithms without subscripts are natural. Suppose $H\ge T_3(2\ell+488)$. Then $h=\log H\ge(\log 2)2^{2^{488}R^2}>R^{2^{600}}$. The $n=17$ calculation of **criterion_budget.md** gives $F(a,2,n,k)<h$. Put $J=16Mh$. In particular $J\ge F\max(1,\log16)$. The check in **scales.py** uses integer logarithm bounds from the explicit function, including the maximum with 2000 at this small value of $n$.

## 2. Ten pairs, five contacts

Reverse the window so $Y_4=H$, using convexity. The identity
$$Y_i^2=(1-i/4)Y_0^2+(i/4)H^2-i(4-i)$$
gives $Y_i\ge H/3$ for $i=1,\ldots,4$. If $Y_0=0$, then $H$ is even and $(H/2)^2-Y_1^2=3$, impossible at this height. Let $x=(T,S)$, $r=\log Y_0/h$ and $w_z=\log\max(1,|z|)/h$. Then $0\le r\le1$, $w_T=2r$, $w_S\le 2$ by $4S=H^2-T-16$.

Assign each prime dividing $\prod_i Y_i$ to the unordered pair $\nu$ of indices with the two largest root valuations, breaking ties by index. For each $i\in\nu$ include that prime to its full valuation in $Y_i$ in the integer $d_{\nu i}$. Take empty products equal to one. The products $u_\nu=\prod_{i\in\nu}d_{\nu i}$ are coprime across distinct pairs. Within a pair the two factors need not be coprime. Write
$$ M_i(x)=T+iS+i^2=d_{\nu i}^2 q_{\nu i},\quad q_{\nu i}\in\mathbb Z.$$
For the top three indices $i,j,l$ and third valuation $v$, the determinant of columns $1,t,Y_t^2$ at those marks shows the prime to power $2v$ divides $|(j-i)(l-i)(l-j)|\in\{2,6,12,16\}$. The only loss occurs at 2 and is at most $6\log 2$. Therefore
$$4+r-12/h\le\sum_\nu w_{u_\nu}\le5.$$
This charges both contacts with their actual exponents. No separate auxiliary conditions for pairs are counted.

## 3. From dimension to simultaneous derivative conditions

For each prime $p>k$ use scalar polynomials in Witt slots over $\overline{\mathbb F}_p$, with slot $j$ of weight $p^j$. Set $P=p^{n-1}$ and $D=AP$. Apply the dimension lemma specified in §1 with its finite arithmetic certificate. It supplies a nonzero $f$ of degree at most $2D$ whose monomials have $T$-degree at least $(L/q)D$. For all five marks in coordinates $U=M_i,V=S$, the substitution $U=G^2$ makes the result divisible by $G_0^{\lceil \sigma D\rceil}$. Write
$$ f_\alpha(X)=[\Xi^\alpha]f(X+\Xi),\quad \mathrm{wt}(\alpha)\le 6nP,\qquad b=\lfloor .800001 A\rfloor,$$
where $X$ is the formal pair corresponding to $x$ and addition is Witt addition.

First the divisibility holds with $U=G^2Q$ for a free Witt variable $Q$. At any constant unit $Q$ a square root exists in the truncated Witt ring since the residue field is algebraically closed, 2 is invertible and the kernel of the base map is nilpotent. Substituting $G$ times that root preserves the base factor. Density of this unit locus gives the polynomial identity in $Q$.

Next set $U=G^2Q+\Delta$. In the translation formula scale both $\Xi$ and $\Delta$ by $C_*=[G_0]^{n+2}$, where brackets denote a Teichmüller lift. This equals $G^2W$ for a polynomial Witt vector $W$, by expanding $(G-(G-[G_0]))^{n+2}$ and using $(G-[G_0])^n=0$. The marked coordinate after translation has the form $G^2(Q+W(\Delta+\Xi_T+i\Xi_S))$. The other coordinate remains free to specialize. Scaling a slot $j$ multiplies it by $G_0^{(n+2)p^j}$. Consequently each coefficient of $\Delta$-weight at most $P$ for $f_\alpha$ has base exponent at least
$$ \sigma D-(n+2)(6n+1)P\ \ge bP .$$
For any pair $i,j$, make both substitutions $M_l=G_l^2 Q_l+\Delta_l$ simultaneously. Solve the two affine equations in the Witt ring, possible since $p>4$. In the one-mark calculation substitute this expression for the complementary coordinate $S$. No term of high $\Delta_i$ weight can produce a term of lower weight by this polynomial substitution, and divisibility of the low terms persists. Applying the argument separately to both indices gives divisibility of every coefficient of total discrepancy weight less than $P$ by
$$ (G_{i0}G_{j0})^{bP} .$$
These are independent indeterminates in the polynomial ring. No coprimality of the two actual factors in a pair is used.

Finally the logarithmic cost of $f_\alpha$ is at most
$$ AP(4-2(1-r)L/q) \le (D_d-1)P,\qquad D_d=b\sum_\nu w_{u_\nu}.$$
Indeed every parent monomial of $f$ has this first bound since $w_T=2r$ and $w_S\le2$. Translation in each coordinate separately and coefficient extraction cannot increase the cost. Since $L/q\ge .4$, the difference $.800001(4+r)-(4-2(1-r)L/q)$ is at least $.000004$ throughout the interval. The floor and the $12/h$ loss together cost at most $5+12A/h$, leaving more than 1. The ordinary weighted degree of each derivative is at most $2AP$.

## 4. Elimination and preparation of rows

For the direct version use **factorial-elimination.md** with degree parameter $2A$. Put $\Gamma=2nA$ and $N=\Gamma+1$. The required threshold is
$$ E_3=(3n+2)N(3n-3)!(N+1)^{3n-3}+6n.$$
For the strengthened version use **partial-elimination.md**. Its threshold is
$$ E_2=(3n+2)\Gamma(2n-2)!(\Gamma+1)^{2n-2}+4n.$$
For the energy version use **energy.md** together with **partial-elimination.md**. Replace $\Gamma$ in $E_2$ by $\lceil(2+(2n-1)/q)A\rceil$. The necessary energy bound is part of both dimension lemmas.

In every case the selected threshold is strictly below $2^\ell$, by the exact integer checks in **scales.py**. Each argument works because $p>k>R$ for its chosen $R$. We obtain a nonzero $B$ over the algebraic closure, of degree at most $R$, and multipliers of degree at most $RP$ satisfying
$$ B(X_0^P)=\sum_\alpha R_\alpha f_\alpha.$$
The $6nP$ allowance above covers all three versions. Only the bound on $B$ is used to choose the integer data before the prime is selected.

We use a single vector of moments to produce all rows, reducing the number of coordinates from order $R^4$ to order $R^2$. Let $\mathcal J$ list the monomials in two variables of degree at most $R$, with $l=|\mathcal J|\le R^2$. Let $\mathcal I$ list those of degree at most $2R$, with $l'=|\mathcal I|\le 3R^2$. Set $t=\lceil\exp(Mh)\rceil$, $y=(x^\beta)_{\beta\in\mathcal I}$ and $\Lambda=\mathbb Z y+t\mathbb Z^{l'}$. For the avoidance lemma take its radius to be $2R$. Its hypotheses hold since $c\le(64(2R)^{2^{421}})^{-1}$ and $h\ge(2R)^{2^{422}}$.

The dual lattice consists of vectors $b/t$ with integral $b$ and $b\cdot y\in t\mathbb Z$. If $\|b\|_2\le\exp(4ch)$ then $|b\cdot y|\le l'\exp((4R+4c)h)<t$. In that case $b\cdot y=0$ implies $b=0$ by **moving_avoidance.md**. Hence the first minimum of the dual exceeds $\exp(4ch)/t$. By Minkowski's second theorem applied to the lattice and its dual, the product of all paired minima $\lambda_i(\Lambda)\lambda_{l'+1-i}(\Lambda^*)$ is at most $(l')^{l'}$, using the inscribed cube in the Euclidean ball. Each paired product is at least 1 by integrality and dimension. Consequently there is an independent list of $l'$ vectors of $\Lambda$ with norm at most $(l')^{l'}t\exp(-4ch)$.

The determinant $\det(z_{\alpha+\beta})_{\alpha,\beta\in\mathcal J}$ is a nonzero polynomial on $\mathbb Q^{l'}$. Indeed there are $l$ rational points at which the square monomial evaluation matrix $C$ is invertible, since evaluations span the dual over an infinite field. Taking $z_\gamma$ to be the sum of the corresponding $\gamma$-monomials over these points gives the matrix $C^t C$. Composing the determinant with the invertible linear map from our $l'$ independent vectors still gives a nonzero polynomial of degree $l$. It does not vanish on the entire grid $\{0,\dots,l\}^{l'}$ by univariate interpolation in succession. Choose such an integer combination $v$ with nonzero determinant. Since $ll'(l')^{l'}<\exp(2ch)$, this yields
$$ v_\gamma=u x^\gamma+t w_\gamma,\quad 0\le u<t,\quad |v_\gamma|\le t\exp(-2ch),\quad |w_\gamma|\le 1+|x^\gamma|.$$
Let $M_{\rm exc}=\det(v_{\alpha+\beta})$. Its logarithmic height is at most $\log(l!)+l(Mh+1)<kJ$.

## 5. The two steps with shared coordinates

Use **null-transfer.md** for the dictionary and the first step. The following specifies the altered second step and all altered counts. The integer coordinates are $T,S$, the twenty $d$ and twenty $q$ values, $t,u$, and $v_\gamma,w_\gamma$ for $\gamma\in\mathcal I$. The equations are the twenty equations in §2 and
$$ \rho_\gamma=v_\gamma-u x^\gamma-tw_\gamma=0.$$
There are $44+2l'$ variables, $20+l'$ equations, and ten divisor positions, all at most $a=10R^2$. Degrees are at most $2R+1$ and coefficients have absolute value at most 16. Each log-plus height is at most $4Mh=J/4$, including the ten products and $t$. Set $\tau_z=\log\max(1,|z|)/J$.

Take $\gamma_0=(D_d-1)h/J$ with the ten products to the common exponent $b$. Take $\gamma_1=(M-c)h/J$ with $t$ to exponent one and nine copies of 1 to exponent zero. Both budgets are nonnegative, with respective gaps at least $h/J$ and $ch/J$, both at least $1/k$. Coprimality is required separately at each step. The theorem in **criterion_budget.md** supplies one prime $p>k$ not dividing $M_{\rm exc}$ at which every member of the second null subspace evaluates to zero.

Now choose $f$ and $B$ at this prime. Every $f_\alpha$ used in §4 belongs to the first null subspace by §3 and the first-step argument of **null-transfer.md**, with its degree parameter set to $R$. Write $B=\sum_{\beta\in\mathcal J}\lambda_\beta X^\beta$. For each $\alpha\in\mathcal J$ form
$$ V_\alpha=\sum_\beta\lambda_\beta v_{\alpha+\beta,0}^P.$$
Here the subscript 0 means the base slot. Its degree is at most $P$ and its cost is at most $\gamma_1P$ since $\log t\le Mh+1$ and $ch>1$. Write $r_\gamma$ for the formal Witt evaluation of $\rho_\gamma$. In characteristic $p$ we have the identity
$$V_\alpha=u_0^P X_0^{P\alpha}B(X_0^P)
       + t_0^P\sum_\beta\lambda_\beta w_{\alpha+\beta,0}^P
       + \sum_\beta\lambda_\beta r_{\alpha+\beta,0}^P .$$
The first sum after expanding $B$ has first-step members times multipliers of degree at most $(2R+1)P$. The second term has the required divisor $t_0^P$. Each last term belongs to the discrepancy subspace by its input weight $P$. Thus $V_\alpha$ belongs to the second null subspace, the nine additional positions being automatic. All rows now evaluate to zero. The base slots specialize to the integers modulo $p$, fixed by the $P$-power map. This contradicts invertibility of the moment matrix since $(\lambda_\beta)\ne0$. This completes the proposed deduction.
