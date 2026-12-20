# A five-contact dimension lemma at Witt length 17

This note gives a paper proof using two successive applications of univariate interpolation. We keep the earlier square conditions when estimating the cost of each later one. All numerical comparisons are rational and are checked in **scales.py**.

## 1. Statement

Let $p>4$ be prime and work over $\overline{\mathbb F}_p$ with two Witt vectors of length $n=17$. Put
$$
 m=2n-1=33,\quad P=p^{n-1},\quad A=2^{29},\quad D=AP,\quad
 q=85,\quad d=D/q,\quad L=34,\quad C=2q=5L,\quad
 b=.800005q=2L+\epsilon,\quad \epsilon=.000425 .
$$
Slot $j$ has degree $p^j$ and energy $jp^j$. Both weights add on products of indeterminates. An upper bound on either weight applies to every monomial. Define $M_i=T+iS+i^2$ by Witt operations for $i=0,\ldots,4$.

There is a nonzero scalar polynomial $f(T,S)$ of degree at most $Cd=2D$ and energy at most $md$ such that in every chart $(U,V)=(M_i,S)$ it satisfies both conditions below.

* Each term has $U$-degree at least $Ld=.4D$.
* Substitution $U=G^2$ gives divisibility by $G_0^{\lceil bd\rceil}$.

The crucial choice is $C=5L$ and $L>m$. The first makes several large quadratic counts cancel. The second ensures that neither positive-slot degree by itself ever reaches $Ld$.

### Coordinate rules

Affine Witt changes of coordinates with constant coefficients preserve both upper bounds, as do their affine inverses when defined. All charts $(M_i,M_j)$ with $i\ne j$ are invertible since $p>4$. In a change of complement holding $U$ fixed, the factors in $U$ stay unchanged and additional factors can only increase its degree. Thus a low-degree restriction in $U$ is independent of the complement.

Here are the weight facts used in the counts. Addition is homogeneous and slot $j$ involves slots only up through $j$. For multiplication, split each vector into shifted Teichmüller summands. A product of summands at $a,c$ in characteristic $p$ is supported at $a+c$, with value $x^{p^c}y^{p^a}$ if $a+c<n$. Its energy is $(a+c)p^{a+c}$. Adding the products proves the energy bound, including when one vector is specialized to a constant. The degree in each input of a product is separately homogeneous in slot weights. In particular $U=G^2$ doubles the $U$-degree into the $G$-degree and does not increase energy. For positive $j$ the $j$-th slot of $H^2$ is $2H_0^{p^j}H_j$ plus a polynomial in lower slots.

## 2. Counting the low-degree conditions

Let $\mathcal V$ denote the space with the two upper bounds. Fix an array of exponents of the positive slots in both variables of energy at most $md$. Their degrees divided by $d$ are denoted by $X,Y$ respectively. Then $X+Y\le m<L$. Use the uniform distribution over all such arrays. Normalize dimensions by the number of arrays times $d^2$. The base exponents lie in a right triangle, giving normalized dimension at least the mean of
$$D_0=(C-X-Y)^2/2.$$
For one mark the cost of killing all terms with total $U$ degree below $Ld$ is at most the mean of
$$D_1=(L-X)(C-Y-(X+L)/2)$$
up to rounding. This is the integral from $X$ to $L$ of $C-t-Y$.

In the dual of $\mathcal V$ let $B_i$ be the span of these coefficient conditions for mark $i$. The preceding complement invariance shows that $B_i$ does not depend on the complementary variable. In order $i=0,\ldots,4$, save at least the dimension of $B_i\cap\sum_{j<i} B_j$ from the sum of costs. For every $j<i$, in $(U,V_j)=(M_i,M_j)$ the coefficients with both degrees below $Ld$ lie in this intersection.

To bound the combined rank, use $V=S$ and group columns by the entire $U$ monomial and the positive $V$ exponents. If normalized total $U$ degree is $u<L$, there are $a_0=\lfloor(C-u-Y)d\rfloor+1$ columns allowing the base exponent in $V_0$ to vary. Order positive $V$ exponents lexicographically from the highest slot down. The inverse change
$$ V=(V_j-U-(j^2-i^2))/(j-i) $$
has each positive slot equal to a nonzero scalar times the corresponding slot of $V_j$ plus terms with lower $V_j$ slots. The same positive exponent vector can survive only by all diagonal choices. In that case the positive $U$ exponents are unaffected. The base substitution can only increase the $U_0$ exponent, so ordering by that exponent next makes a block triangular matrix.

The diagonal block extracts the first $\lceil (L-Y)d\rceil$ Taylor coefficients of the polynomial in $V_0$ at each of the $i$ distinct points $-i-j$, up to nonzero scalars. These are coefficient extractions without division by factorials. Its rank is the lesser of $a_0$ and the total requested multiplicities, as the kernel is divisibility by the product of the corresponding powers of distinct linear factors. Both quantities are at least $i(L-Y)d$, since $C=5L$ and $i\le4$. Taking full-rank square minors in these diagonal blocks gives the sum of their ranks as a lower bound even with off-diagonal entries present. For a fixed positive array there are at least $(L-X)d$ choices of the first base exponent. Summing the savings gives at least the mean of
$$ S=10(L-X)(L-Y). $$

## 3. Keeping all earlier square conditions

Having imposed all low-degree conditions, now impose the square conditions in order $i=0,\ldots,4$. At mark $i$ form the image in coordinates $(G,V)$ by $M_i=G^2,\ V=S$, reducing modulo $G_0^{\lceil bd\rceil}$. The cost is the dimension of this image on the remaining space.

Use the ambient space of all surviving monomials with energy at most $md$, even total $G$ degree $2td\ge2Ld$, and $V$ degree at most $(C-t)d$. The normalized positive degrees $X,Y$ now refer to $G,V$. The exponent in $G_0$ is $(2t-X)d$, so $L\le t<(X+b)/2$. For fixed positive slots, $t$ has mesh $1/d$ by parity. A block with fixed full $G$ monomial and positive $V$ exponents has $a_0=\lfloor(C-t-Y)d\rfloor+1$ columns when $t+Y\le C$.

Each $j\ne i$ gives conditions on this image. They are valid on the residue classes since the substitutions leave $G$ unchanged.

* For $j>i$, use the chart $V_j=M_j$, holding $M_i=G^2$ fixed. The coefficients of total $V_j$ degree below $Ld$ vanish by the earlier low-degree conditions.
* For $j<i$, substitute $M_j=H^2$ with $H$ independent, still holding $M_i=G^2$. All terms below base exponent $bd$ in $H_0$ vanish because the square condition at $j$ has already been imposed. This follows also by first applying the square at $j$ with complementary coordinate $M_i$, then substituting $M_i=G^2$ and reducing in $G_0$.

The same triangular argument applies to both lists. For $j>i$ it gives multiplicity $\lceil(L-Y)d\rceil$ at $-i-j$. For $j<i$ the change of $V$ is now $(H^2-G^2-(j^2-i^2))/(j-i)$. On the diagonal of the positive exponent vector it contributes a nonzero scalar times $H_0^{Yd}$ times the corresponding positive $H$ monomial. Holding the $G$ monomial fixed on the diagonal gives the base polynomial evaluated at $-i-j+H_0^2/(j-i)$. Thus for every $r\ge0$ with $Yd+2r<bd$ the coefficient at $H_0^{Yd+2r}$ extracts its Taylor coefficient of order $r$ up to a nonzero scalar.

All these rows are coefficients of unrestricted target polynomials modulo the indicated base powers, so there is no issue of having to fit additional exponents within an input degree bound. The off-diagonal base terms can only increase the $G_0$ exponent. Applying Hermite interpolation again removes at least the minimum of $a_0$ and
$$ d\big((4-i)(L-Y)+i(L-Y/2)\big), $$
since $b\ge 2L$. Therefore the normalized cost for each mark is bounded above, up to rounding, by the mean of
$$ D_{2,i}=\int_0^{(X+\epsilon)/2} (a_iY-v)_+\,dv,\qquad a_i=3-i/2.$$
Indeed subtract the multiplicities from $(C-t-Y)d+1$, take the positive part, and write $v=t-L$. The extra $1$ per block counts toward rounding. Both this count and $D_1$ use decreasing nonnegative integrands on intervals of length at most $C$, bounded by $C$. A Riemann sum of mesh $1/d$ over such an interval costs at most $2(C+1)/d$ extra, and rounding the other base exponent costs at most $(C+1)/d$. For all ten upper counts together allow $100(C+1)/d<10^{-6}$ since $P\ge5^{16}$.

## 4. A quadratic expression

The discrete distribution is symmetric in $X,Y$. In the mean, $D_0-5D_1+S$ equals $6XY-3(X^2+Y^2)/4$, by expanding and using $C=5L$. For each remaining integral,
$$ D_{2,i}\le a_iXY/2-X^2/8+(X/2-a_iY)_+^2/2+\epsilon a_iY/2.$$
The first three terms give the integral exactly at $\epsilon=0$. Thus a lower bound on the remaining normalized dimension is the discrete mean of
$$ W(X,Y)=XY-\tfrac78 X^2-\tfrac12\sum_{i=0}^4 (X/2-a_iY)_+^2-5\epsilon Y $$
minus the preceding rounding allowance.

For exponent $I_{lj}$ use a cell of width $jp^j/d$ with lower endpoint $jp^jI_{lj}/d$, for $l=1,2$ and $1\le j<n$. Each cell has the same volume. Their union contains the nonnegative simplex of radius $m$ and is contained in the simplex of radius $m+\eta$ where
$$ \eta=5nq/(2A), $$
since $\sum_{j=1}^{n-1}jp^j/P\le 5n/4$. Its relative excess volume is at most $\exp(\eta)-1<2\eta$. On each block of coordinates sum with weights $1/j$ to obtain continuous $X,Y$. Their changes from the discrete anchors are at most $\eta$. More precisely, the shift per coordinate is at most $\lambda=5q/(4A)$, by summing $p^j/d$ without the factor $j$. On $0\le X,Y\le34$, the Lipschitz constant of $W$ in maximum norm is at most $500$, by summing absolute partial derivatives.

Compare the unnormalized integral on this union to the one on the simplex, dividing both by the smaller simplex volume. This compares the discrete mean multiplied by a positive volume ratio to the continuous mean, sufficient to prove positivity. The volume ratio is below $1.01$. The cost for moving the corners into the cells is at most $505\lambda$. Rounding, including the volume ratio, costs less than $2\cdot10^{-6}$. On the extra shell use
$ W\ge -1.5X^2-5\epsilon Y.$
The integral of $X^2$ on the full outer shell divided by the smaller volume is at most $2\eta\,\mathbb E X^2$, since by scaling its ratio to the inner integral is $(1+\eta/m)^{m+1}-1\le 2\eta$. The inequality follows from $\eta<10^{-4}$ and the exponential series. The same bound holds for $Y$ with power $m$. As shown below $\mathbb E X^2<14$, $\mathbb E Y<4$ on the inner simplex. The shell costs at most $43\eta$.

## 5. Evaluation by moments

Add slack so the $m$ coordinates sum to $m$. Multiplying by an independent gamma variable $Z$ of shape and rate $m$ gives independent exponential variables of mean one, by the simplex change of variables. Then $ZX,ZY$ independently have the law of the maximum of $n-1$ such exponentials. Indeed each is a sum of independent exponentials divided by $j=1,\ldots,n-1$, the spacings of the ordered sample.

Write $u=\sum_{j=1}^{n-1}1/j$, $v=\sum_{j=1}^{n-1}1/j^2$. Since $\mathbb E Z=1$ and $\mathbb E Z^2=(m+1)/m$, the expected quadratic part without tails is
$$ \mathbb E(XY-7X^2/8)=\frac m{m+1}\frac{u^2-7v}8 .$$

For each $a=a_i$ the tail loss is at most
$$ \tfrac18\mathbb E (ZX-2aZY)_+^2
 \le \tfrac{n-1}{4}\mathbb E\exp(-2a ZY)
 =\frac{n-1}{4\binom{n-1+2a}{2a}}.$$
The first inequality uses homogeneity and $\mathbb E Z^2\ge1$. For the second, condition on $ZY$ and integrate the union bound $\Pr(ZX>t)\le(n-1)e^{-t}$. The last identity follows by multiplying the Laplace transforms of the independent spacings. Also $\mathbb E Y=u$. The rational certificate in **scales.py** checks
$$
 \frac{m(u^2-7v)}{8(m+1)}
 -\frac{n-1}{4}\sum_{j=2}^6\binom{n-1+j}{j}^{-1}
 -5\epsilon u -43\eta-505\lambda-2\cdot10^{-6} > .002 .
$$
Thus the simultaneous kernel has positive dimension for every $p>4$.
