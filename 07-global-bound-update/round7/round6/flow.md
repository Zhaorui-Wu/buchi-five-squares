# Nilpotent increments in the direction of the second coordinate

This addendum to **log_shift.md** changes the first-step transfer and the order used in its first projection. Its only flow is the exponential of a polynomial derivation evaluated at a nilpotent Witt element. It uses neither a convergence argument nor ordinary exponentiation in a finite field.

## 1. Parameters and derivative profile

Use $n=18$, $A=2^{200}$, $R=2^{1104}$, $P=p^{17}$ with $p>k\ge R^{14}$. Take the length 18 contact polynomial $f$ of **amp.md** in the original order $T,S$. Write
$$
 q=25.5,\qquad L=10.21,\qquad \sigma=.800514,\qquad
 a=\lfloor4281A/10^7\rfloor,\qquad b=\lfloor\sigma A\rfloor-20 .
$$
Slot $j$ has raw weight $p^j$. A polynomial of raw weight at most $uP$ belongs to $\mathcal D_u$. Costs in this note are the normalized degrees in each label multiplied by its log-plus height divided by $h=\log H$. In particular $w_T=2r$, $w_S\le2$ and $w_{Y_i}\le1$, where $r=\log Y_0/h$.

Use the first ten divisors and exponent $b$ of **log_shift.md**, and the same cap $b\sum_\nu w_{u_\nu}-1$. Add 25 integer labels for the five roots and the twenty quotients $h_{\nu i}=Y_i/d_{\nu i}$, with the 25 equations
$$
 M_i-Y_i^2=0,\qquad Y_i-d_{\nu i}h_{\nu i}=0
 \quad (M_i=T+iS+i^2,\ i\in\nu\text{ in the second equation}).
$$
The earlier labels and equations may all be retained. The extra labels have log-plus height at most $h$. The equations have degree at most two and coefficient bound 16. Include $\prod_i Y_i$ in the excluded integer as before. Write $N_1$ for the first null space and $\mathcal A$ for the discrepancy subspace of **components.md** for this augmented system.

For ordinary Witt translation coefficients $D_I f$, put
$$
 \omega(I)=6\sum_{j=0}^{17}p^j I_{T,j}+6I_{S,0}
                    +2\sum_{j=1}^{17}p^j I_{S,j}.
$$
We will prove there is a single ordinary polynomial $\mathcal U_0$ on the two powered base slots of degree below $2^{50}A$, nonzero at evaluation, such that
$$
 \mathcal U_0D_I f\in (N_1+\mathcal A)\mathcal D_{2^{50}A}
                     \qquad(\omega(I)\le6aP).                    \tag{1}
$$
In particular all mixed derivatives through ordinary raw order $aP$ are covered. Pure positive-slot increments of $S$ are covered through raw order $3aP$. The profile is subadditive under iteration of translation coefficients. In Witt addition, a slot $j$ uses only slots with indices at most $j$, with ordinary raw weight exactly $p^j$ in each monomial. The cost per unit raw weight in $\omega$ is nonincreasing along either vector. Thus a coefficient of a double translation can only involve single-translation coefficients with $\omega$ at most the sum of the two costs. This observation will be used on the unmodified derivative identities, before multiplying by $\mathcal U_0$.

## 2. An exact flow preserving the square equations

On the polynomial ring in $T,S,Y_0,\ldots,Y_4$ over $\mathbb Z[1/17!]$ define the derivation $\mathscr D$ by
$$
 \mathscr D T=\mathscr D Y_0=0,\quad \mathscr D S=B=\prod_{i=1}^4Y_i,\quad
 \mathscr D Y_i=\frac i2\prod_{\substack{1\le j\le4\\j\ne i}}Y_j
 \quad(1\le i\le4).
$$
It annihilates each $M_i-Y_i^2$ by differentiation. Let $\xi$ be the Witt vector with zero base and independent positive slots. Then $\xi^{18}=0$ over every characteristic-$p$ coefficient algebra in use, and $17!$ is a Witt unit. Evaluate the substitutions
$$
 S^*=\sum_{l=0}^{17}\frac{\mathscr D^l S}{l!}\xi^l,\qquad
 Y_i^*=\sum_{l=0}^{17}\frac{\mathscr D^l Y_i}{l!}\xi^l
$$
by Witt operations. The higher Leibniz formula modulo $\xi^{18}$ gives
$$
 T+iS^*+i^2=(Y_i^*)^2+(M_i-Y_i^2),\qquad (Y_i^*)_0=(Y_i)_0 .
$$
The variables $Y_i$ here are independent Witt labels, so these are polynomial identities before imposing any discrepancies.

Use $W_t(T,S^*)=\prod_{i\ne t}(T+iS^*+i^2)$ for $t=0,1$, a free Witt increment $\eta$, and an ordinary scalar increment $\lambda$ with Teichmüller representative $[\lambda]$. Set
$$
 T'=T-W_1(T,S^*)\,\eta,\qquad
 S'=S^*+W_1(T,S^*)\,\eta+W_0(T,S^*)[\lambda].
$$
As in **log_shift.md**, $M_i(T',S')$ is a multiple of $T+iS^*+i^2$, since the increment has coefficients $i-1$ and $i$ respectively. The order of the substitutions matters.

## 3. Coefficients in the first null space

Assign the increments $\eta_j,\lambda,\xi_j$ the respective costs $6p^j,6,2p^j$ in raw units. Every coefficient of $f(T',S')$ in these increments of cost $\le6aP$ belongs to $N_1$.

For the height check, first treat $S^*$ as an independent variable. As in §2 of **log_shift.md**, each coefficient at ordinary raw weight $w$ in $(\eta,\lambda)$ has raw degree at most $2AP+3w$, and minimum $T$-degree at least $(L/q)AP$. Indeed $W_1$ contains $T$, so the substitution for $T$ retains this minimum. The original variables in this estimate are assigned raw weight 1 at base and $p^j$ in slot $j$. The expression for $S^*$ is independent of $T$. Moreover $\mathscr D^l S$ has weighted degree at most $2+2l$ on assigning weight 2 to $S$ and 1 to each root. Each differentiation replaces a variable by a polynomial of weight at most 2 more than that variable. After Witt evaluation slot $j$ respects these same upper bounds multiplied by $p^j$, by homogeneity of Witt addition and multiplication. Equivalently, assigning $\xi_j$ negative weight $-2p^j$ bounds the weight of $(S^*)_j$ by $2p^j$. Thus a further coefficient of ordinary raw weight $w'$ in $\xi$ has cost at most
$$
 4A-2(1-r)(L/q)A+(6w+2w')/P .
$$
The original estimate therefore still applies. Its gap from $b(4+r)$ is at least $5b-4A-6a\ge20$ since $2L/q\ge\sigma$. The loss from the prime 2 is at most $12b/h<1$. Ordinary normalized degree in the variables of the system is at most $4A+6a<5A$ by the same argument, assigning 2 to both $T,S$ and 1 to all roots.

Here is the discrepancy check for a pair $\nu=\{i,j\}$. Solve the two independent mark equations in the Witt ring, using for $l=i,j$ the substitutions
$$
 Y_l=G_l h_{\nu l}+\Lambda_l,\qquad
 M_l=Y_l^2+\Theta_l .
$$
All other roots remain independent. Fix one index $l$ and abbreviate $G=G_l$, $g=G_0$. Scale both $\Lambda_l,\Theta_l$ by $[g]^{20}$. The new base slot of $Y_l^*$ is
$$ g\,u,\qquad u=(h_{\nu l})_0+g^{19}(\Lambda_l)_0 . $$
In the polynomial ring localized at $u$, $[g]^{20}$ is divisible by $(Y_l^*)^2$. Indeed $[gu]^{20}$ is divisible by $(Y_l^*)^2$ by the nilpotence calculation of **prior/main.md**, and $[u]$ is a unit. Therefore $T+lS^*+l^2=(Y_l^*)^2+[g]^{20}\Theta_l$ is a multiple of $(Y_l^*)^2$, as is the final translated mark. Apply the square-contact identity of $f$ with freely varying cofactor and complementary coordinate. The resulting translated polynomial is divisible by $g^{\lceil\sigma AP\rceil}$ in this localization. Since $g\nmid u$, divisibility holds already in the original polynomial ring. Freeness of the quotient label $(h_{\nu l})_0$ is important here.

Removing the scaling for terms of combined discrepancy weight $<P$ costs at most $20P$. The argument for the other index uses independent discrepancy variables and the other free $G$-label, giving the factor $(G_{i0}G_{j0})^{bP}$. Restore $G_l=d_{\nu l}$ and the four discrepancies at their original formal Witt expressions. Higher-weight terms use the discrepancy subspace exactly as in **prior/null-transfer.md**. The pair substitutions multiply degrees by at most four, and restoration of the degree-two equations by at most two, so $40A$ covers the required degrees. This proves the first-step membership claimed at the start of this section.

## 4. Inverting the increments with a polynomial degree bound

Let $U=T'-T$ and $V=S'-S$ in the Witt ring. Regard the map from $(\eta,\lambda,\xi)$ to $(U,V)$ as a polynomial map of the individual slots. Put
$$
 \Pi_M=\prod_{i=0}^4 (T_0+iS_0+i^2),\quad
 \Pi_Y=\prod_{i=0}^4(Y_i)_0,\quad \Pi=\Pi_M\Pi_Y .
$$
Localize the coefficient domain of raw slots at $\Pi$ and take formal power series in the slots of $U,V$ about zero. We give the details of the inverse to bound denominator and numerator degrees.

The Witt expressions for $U,V$ before taking slots are sums of monomials in $\eta,[\lambda],\xi$ of positive ordinary degree, with Witt polynomial coefficients in the system labels. In slot $j$ every increment monomial has ordinary raw weight at least $p^j$. Its part of weight exactly $p^j$ comes from the Witt sum of the linear terms. Any monomial involving an increment of slot $j$ either is a single linear term of the slot map or has weight at least $2p^j$. To check the latter assertion, for a monomial of degree $d$ in the Witt expressions, its slot $j$ has increment weight $d p^j$ by separate homogeneity. In the addition law, terms other than the direct sum of slot $j$ involve exclusively lower slots. The same observation shows each monomial in $U_j$ contains $\eta$-variables of total raw weight at least $p^j$, since $U=-W_1(T,S^*)\eta$. Negation here is multiplication by a constant.

The linear matrix is block diagonal by slot. With input order $(\eta_0,\lambda)$ at base, or $(\eta_j,\xi_j)$ at $j>0$, the block is
$$
 \begin{pmatrix}
 -w_1^{p^j}&0\\ w_1^{p^j}&b_j^{p^j}
 \end{pmatrix},\qquad
 w_t=(W_t(T,S))_0,\qquad b_0=w_0,\quad b_j=B_0\ (j>0),
$$
where $B_0$ here denotes the base of $\prod_{i=1}^4 Y_i$. This follows from the linear term $\mathscr D S=B$ of the flow and Witt multiplication by a fixed vector. The matrix is invertible in the localization. The inverse series exist by recursively solving the equations in increasing ordinary polynomial degree in the input slots $U,V$. The upper row uses only the $U$ equation.

The inverse substitutions for $\eta_j,\lambda,\xi_j$ have minimum $\omega$-weights at least $6p^j,6,2p^j$ respectively. To see this inductively, the first-row nonlinear terms have $\eta$-weight at least $p^j$ in ordinary raw units, yielding $6p^j$ in $\omega$. The second row at $j>0$ uses the weaker bound of $2p^j$ from ordinary raw weight, and at base all increments have weight 6. The linear terms satisfy these bounds as well. In particular all inverse series have minimum ordinary raw weights at least those of the slots they replace, by the same induction with ordinary raw weights.

For an explicit size check, in slot $j$ every coefficient before inversion has normalized-variable raw degree at most $1000p^j$ in the original slots. Indeed $\mathscr D^l S$ has ordinary degree at most $2+2l\le36$ and the products defining $W_t$ have at most four such factors. Each inverse linear block uses denominators dividing $\Pi^{p^j}$. After clearing to this denominator each coefficient in the recursive equations, linear or nonlinear, has original-slot degree at most $2000p^j$. The estimates are raw, with weight $p^i$ for a variable of slot $i$.

For clarity about repeated inversion, expand any term of a coefficient by successive use of the recursive equations. Associate to an occurrence at slot $j$ a weight $p^j$. A leaf is a single input slot. At a nonlinear node of weight $p^j$ the child weights sum to at least $p^j$, or at least $2p^j$ if any child has the same index $j$. All child indices are at most $j$. If the total leaf weight is $w$, the sum of the weights of **all** nodes is at most
$$ (j+2)w-p^j $$
for a tree rooted at $j$. This holds for a leaf. If all child indices are lower, apply the inductive bound $(j+1)w_i-p^{j_i}$ to each child subtree, add $p^j$, and use $w\ge p^j$. If some child has index $j$, use $(j+2)w_i-p^{j_i}$ and $\sum_i p^{j_i}\ge2p^j$. These are finite expansions since each nonlinear node has at least two children. Products of inverse coefficients use forests with the same additive estimate. Thus a coefficient of raw input weight at most $3aP$ has denominator dividing $\Pi^{57aP}$ and numerator of raw degree at most $2000\cdot57aP$ before clearing any unused common denominator.

Let $\mathcal U=\Pi^{120aP}$. For $\omega(I)\le6aP$ the raw input weight is at most $3aP$. Substitute the inverse into the expansion of $f(T',S')$ and extract the increment coefficient $I$. By the minimum-weight bounds only the coefficients proved to be in $N_1$ in §3 occur. Multiplication by $\mathcal U$ clears all denominators, with multiplier degrees below $2^{50}A$ even allowing the unused clearing factors. Thus $\mathcal U D_I f\in N_1\mathcal D_{2^{50}A}$.

Set $\mathcal U_0=\Pi_M^{180aP}$. Since $120a$ is even and $(Y_i)_0^{2P}-(M_i)_0^P$ is the negative $P$-power of a base discrepancy, $\mathcal U-\mathcal U_0$ is a sum of those discrepancy powers times polynomials of degree at most $1200a$ in normalized units. After multiplying by $D_I f$ each such multiplier still has degree below $2^{50}A$. This proves (1). The polynomial $\mathcal U_0$ is ordinary in the two powered base variables and its evaluation is nonzero by exclusion of all root divisors.

## 5. Application of the profile to the one-direction argument

Keep all weights of §§3–4 of **log_shift.md**. The sole projection change is to take
$$ \Delta=\lfloor1215A/10^6\rfloor,\qquad \mu=\lfloor23A/10^6\rfloor. $$
Use the original variable $S$ as the second vector to be eliminated. For every irreducible candidate $C$ of degree at least 2, $C_S\ne0$ because its degree is below $p$ and an irreducible polynomial in one variable over the algebraic closure is linear. Thus there is no interchange of the two variables, and the target cutoff already handles lines.

The initial support step needs arbitrary mixed order $34\Delta_0$, where $\Delta_0=\lceil A/2^{40}\rceil$. Each low coefficient in the determinant adds at most $\Delta P$ in the positive $S$ slots only. All later orders can be charged at the full rate 6. With $\Delta_1=\lceil24965 A/10^9\rceil$, the two required bounds are
$$
 6(34\Delta_0+1+\mu+36)+2\Delta\le6a,\qquad
 68\Delta_0+\Delta_1+3\le a .
$$
They follow directly from the constants. This covers the first projection, the ordinary Hasse steps, the vertical steps, the contraction and the final residue extraction, and separately the derivatives of the old full eliminant. The mixed cost is valid under all iterations by §1. For the new box in the first projection $g>(1+21i)\Delta$ still holds since $g>30A$ and $(1+21i)\Delta<A$. In fact the original weights give $2+21\cdot70/51>30$.

Keep the full ordinary eliminant $B_{\rm old}$ of **amp.md**, taking its unmodified derivative identity. For the local selection and moment test use $B_{\rm start}=\mathcal U_0 B_{\rm old}$. By (1) it belongs to $(N_1+\mathcal A)\mathcal D_R$, and its degree is below $R$. In the expansion of $J_i V_i^N$ in **components.md** the extra $\mathcal A$ terms are admissible directly in the same product as $N_1$. For the last ordinary relation $Q$ of **log_shift.md** we similarly get $\mathcal U_0 Q\in(N_1+\mathcal A)\mathcal D_{R^{13}+2^{50}A}$. This belongs to the enlarged localized test with witness 1. Since $\mathcal U_0$ is nonzero at the point this gives the same contradiction for $C\nmid Q$. We have never differentiated a claim of null-space membership.

With $d_0,g$ as in **log_shift.md**, the resulting coefficient degree bound and common-component cutoff are
$$
 e=39\left\lceil
 \frac{d_0\,17!}{\prod_{i=1}^{17}(1+21i)}(g/\Delta)^{17}
 \right\rceil,\qquad D=\lfloor e/(\mu+1)\rfloor .
$$
They have 385 and 200 bits respectively. All vertical size tests from **log_shift.md** still hold since the degree bound has decreased. The augmented first-step data require 25 extra labels and 25 extra equations, and all other threshold changes follow from the new $D$.
