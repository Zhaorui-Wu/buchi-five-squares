# No surviving line in the zero-cutoff test

This note uses the integer criterion and null-space dictionary of **round6/previous/baseline/prior/criterion_budget.md** and **round6/previous/baseline/prior/null-transfer.md**, and the geometric arguments of **round6/previous/vertical.md** and **round6/geometry/tangent.md**. It needs no moving-curve estimate or moment matrix. All statements are paper deductions on those inputs.

Take the zero-cutoff test of §8 of **round6/previous/vertical.md** with either zero or ten centers. In the exclusion integer include $s^2-4$ where $s=M_2(T,S)=Y_2^2$. It does not vanish over the integers, and its extra logarithmic cost is $\le4h+2$. Keep the five-root and $TS$ exclusions there. One may also include $S^2-4T$ as in **round6/geometry/tangent-consequences.md**. These costs fit the same $R^2h$ allowance. At this test's threshold **no surviving factor through the point is linear**. With the discriminant exclusion the conic argument also applies, so a surviving factor must have degree at least three.

## 1. A line with five full marks

For a line $C$ with $s_*=5$ the map existence proof in §§2–8 of **round6/previous/vertical.md** and the tangent identification in §§2–5 of **round6/geometry/tangent.md** work unchanged. Here are the degree-one checks.

* The normalization is a projective line. No marked line is $C$ since $p\nmid\prod_i Y_i$. In particular the restrictions used in the two strip comparisons in §7 of **round6/previous/vertical.md** are nonzero. Each retained mark has a single simple zero projectively. At most two marks meet at any point.
* The required input $s_*\ge4d+1$ holds with equality and the scale comparison $|s_*-(4+r)d|\le2R^{-75}$ holds whenever $T$ is the larger coordinate, or $u=d=1$. In the former case $T\ge H^2/6$. In the latter case use $|u\alpha-d\beta|\le R^{-75}$. These are all the full-mark cases. The map proof allows constant maps and infinite zero orders of identically zero combinations.
* After interchanging the two formal base slots if necessary $C_{0,y}$ is a nonzero constant. Its function field is simply $K(x)$ and its tangent slope is constant. All the residue, dimension, derivative and determinant arguments still apply. In particular the one-direction proof only assumes that the candidate map differs from the tangent. It does not need either map to be nonconstant. The nonconstancy conclusion of §6 of **round6/geometry/tangent.md** is not used.

Thus the constant tangent direction $[a:b]$ of the line satisfies
$$
 \sum_z\max_i(n_{i,z}/2-k_{i,z})_+\le1.
$$
At most one mark is parallel, meaning $a+i b=0$, and its contribution at infinity is zero. All the other marks meet the line in the affine chart. Each distinct such point costs $1/2$, including a coincident pair. There are at most two such points. Consequently precisely one mark $i$ is parallel and the other four must occur in two pairs.

On the line parallel to mark $i$, the affine function $M_i$ has constant value. At the intersection of marks $j,k$ that value is $(j-i)(k-i)$. We must partition the four remaining offsets into two pairs of equal product. For $i=0,4$ the possibilities up to reflection are $2$ against $12$, $3$ against $8$, and $4$ against $6$. For $i=1,3$ the signs of the products differ. The prime is larger than all possible nonzero differences. For $i=2$ the offsets are $-2,-1,1,2$ and the only equal products are $2$ or $-2$. Thus $s^2-4$ vanishes at evaluation modulo $p$, contrary to its exclusion.

## 2. The only missing case forces an exact integer specialization

If $S$ is larger and $u=0$ for a line, the refined height comparison of §8 of **round6/previous/vertical.md** gives $\log T\le R^{-75}h$. Even $\log T\le h/2$ suffices here. We have
$$
              H^2-4Y_1^2=12-3T .
$$
If the difference is nonzero its absolute value is at least $H$ by factoring the difference of two integer squares. The bound $T\le\sqrt H$ makes this impossible at the stated heights. Thus $T=4$ as an integer. It is important to treat this case separately because then the modified degree sum on a line is only four and the positive margin in the map argument disappears.

In fact, once the specialization is excluded, the same identity gives $T\ge H/4$. For **any** surviving degree with $S$ larger, the refined support comparison gives
$$
 2u\ge u\alpha\ge d\beta-R^{-75}\ge d-d(\log 4)/h-R^{-75}>d-1 .
$$
Thus $2u\ge d$ by integrality. The estimate does not require disjointness of the marks.

## 3. An independent two-step, one-variable calculation for $T=4$

The following calculation uses a separate instance of the criterion on the exact integer specialization. No assertion about transferring the earlier prime is needed. Write
$$
 S=(H^2-20)/4,\qquad
 M_1=S+5,\quad M_2=2S+8,\quad M_3=3S+13 .
$$
These three squares have pairwise coprime positive roots $Y_i$ because $M_2-2M_1$, $M_3-3M_1$ and $3M_2-2M_3$ are all $-2$. A common root gcd would have square dividing 2. For the heights here $S\ge H^2/9$ and $H/3\le Y_i\le H$.

Use four integer labels $S,Y_1,Y_2,Y_3$, the three equations $M_i-Y_i^2=0$, length $n=2$, depth two, $P=p$, $k=2^{16}$ and $J=64h$. Exclude $S$. The first divisors are the three roots each to exponent $b=120$, with cost cap $b\sum_i\log(Y_i)/h-1$. The last divisor is $S$ to exponent $K_*=32768$ with the other two positions padded by 1 to exponent zero, and cap $K_*\log(S)/h-1$. Weights and costs use the convention of **round6/previous/baseline/components.md**, §2. Each cap has slack $h/J=1/64$, and all size and coefficient requirements hold for $h>\max(210,F_{\rm AAC})$. In the integer log majorant of **budget.py**, $\operatorname{upper}(4,2,16,2)+2=21404094458165090$. This requirement follows from either zero-cutoff threshold above.

At the supplied prime let $x,U$ be the two slots of $S$, of raw weights $1,p$. Write $u_i,v_i$ for the two slots of $M_i$. They form an invertible affine Witt chart with $u_i=i x+4+i^2$ in characteristic $p$ and $v_i=iU+c_i(x)$ of raw degree at most $p$. Use
$$
 q=128,\qquad l=168,\qquad m_a=\lceil(q-a)/2\rceil.
$$
Seek $f(x,U)$ of raw degree at most $lp$ and $U$-degree at most $q$, requiring for each $i$ that $[v_i^a]f$ in this chart be divisible by $u_i^{p m_a}$. The unknown count is
$$
 \sum_{a=0}^q ((l-a)p+1)=13416p+129.
$$
There are at most $3p\sum_{a=0}^q m_a=12480p$ scalar conditions, obtained by truncating each coefficient polynomial in $u_i$. Thus $f\ne0$ exists.

Let $D_j$ denote the coefficient of $t^j$ under Witt translation by the base-only increment $(t,0)$, and $\delta=D_1=\partial_x-x^{p-1}\partial_U$. Write $m=\deg_U f\le128$. Every test
$$
                         D_j\delta^a f,\qquad 0\le j<p,\quad 0\le a\le m,
$$
belongs to $N_1$. To check this, give the slots $u_i,v_i$ the auxiliary weights $2,p$ for contact at the chosen mark. The initial order is at least $qp$. Under translation the increment at that mark is the Witt multiple $i(t,0)$, with slots $i t$ and a scalar times $t^p$. Cross terms in the positive sum slot are scalar multiples of $u_i^{p-r}t^r$ for $1\le r<p$. Thus extracting increment order $j$ costs at most $2j$ in contact. The total loss is $<4p$.

Substitute the mark as $G^2+\Theta$ with independent discrepancy $\Theta$. Before adding the discrepancy, the two slots contain factors $G_0^2$ and $G_0^p$ respectively by Witt multiplication. A discrepancy monomial of weight $<p$ uses only the base discrepancy and costs at most another $2p$ by the same cross-term calculation. The surviving factor is at least $G_0^{(q-6)p}$, which suffices for $b=120$. Substitute $G=Y_i$ and $\Theta=M_i-Y_i^2$ back in the Witt ring. All higher discrepancy monomials are absorbed by the discrepancy subspace. The mark chart and inverse have raw degree factor at most one, both quadratic substitutions together cost at most a factor four, and $4l<k$. This proves each required product membership separately. The original tests have normalized degree $\le l$ and cost $\le2l=336$, less than the first cap for $h>210$.

The $K(x)$-span of $f,\delta f,\ldots,\delta^m f$ is stable under $\delta$ by dimension and the product rule, where $K=\overline{\mathbb F}_p$. Since $\delta^p=\partial_U$ and $m<p$, it contains the successive ordinary $U$ derivatives of $f$ and has dimension $m+1$. Indeed $\delta^p$ is a derivation zero on $K(x)$ and takes $U$ to $1$ by Wilson's identity. Take the square coefficient matrix in $1,U,\ldots,U^m$. Its determinant $H_0(x)$ is nonzero and is a combination of these rows by the adjugate. The raw bounds on determinant and multipliers are $(m+1)lp\le21672p$.

In $H_0(x)=\sum_{r<p}x^r A_r(x^p)$ take the largest $r$ with $A_r\ne0$. Then $D_r H_0=A_r(x^p)$. By the product rule this gives $A_r(x^p)\in N_1\mathcal D_{21672}$ and $\deg A_r\le21672$. Divide the ordinary polynomial $X^{K_*}$ by $A_r(X)$. Its remainder $E$ has degree $<21672$ or is zero. At $X=x^p$ it belongs to the second null space by the division identity, since $21672+K_*<k$ and its cost is below the second cap. At evaluation $A_r$ vanishes by the first step, so $E$ evaluates to $S^{K_*}\ne0$ modulo $p$. This contradicts the criterion and excludes the exact specialization at these heights.

## 4. Scope

With the original length-17 zero-cutoff choices, the main test still has $k=R^{700}$ and $42$ labels at depth five, or $112$ labels at depth 25 for ten centers. The same arithmetic majorant gives $\operatorname{upper}(42,5,700\cdot1104,17)+2=820112049852527593113778$, or $143969731827665645970345778$ in the ten-center case. These are sufficient arguments to $T_2$ for the stated geometric conclusion. They do not bound integer windows without a further exclusion of the remaining nonlinear curves.
