# Five simultaneous square contacts with Witt length 17

This is a finite dimension lemma for the two-variable Witt polynomial. It counts shared low-degree coefficient conditions in different affine coordinate systems, then applies the same Hermite interpolation argument a second time after the square substitution. Its integral inequalities are checked by **pairs_check.py** with Python assertions enabled.

## Statement and conventions

Set
\[
 n=17,\quad m=2n-1,\quad A=2^{28},\quad
 q=26,\quad C=2q,\quad L=10.41,\quad b=.80001q .
\]
For any prime $p>4$ write $P=p^{n-1}$, $D=AP$, $d=D/q$. Work over the algebraic closure of $\mathbb F_p$. On two Witt vectors of length $n$ each slot $j$ has degree $p^j$ and energy $jp^j$ for $0\le j<n$. These quantities are added over the factors of a monomial. Write $M_i=T+iS+i^2$ for the five Witt affine forms, with $i=0,\ldots,4$.

There is a nonzero scalar polynomial $f(T,S)$ in the slots with degree $\le Cd=2D$ and energy $\le md$. It has the following properties.

* In coordinates $U=M_i,V=S$ every monomial has degree at least $Ld$ in $U$. In particular its $T$ degree in the original coordinates is at least $(L/q)D$.
* In each such coordinate system, after substituting $U=G^2$ by Witt operations, all terms are divisible by $G_0^{\lceil bd\rceil}=G_0^{\lceil .80001D\rceil}$.

Each assertion remains true with complement $V=M_j$ for any $j\ne i$. Changing a complement while fixing $U$ cannot lower the $U$ degree of an existing factor, or remove a power of $G_0$ after substitution. Consequently in pair coordinates $U=M_i,V=M_j$ one may substitute both squares independently, obtaining divisibility by the product of the two powers of the respective base slots.

The Witt coordinate facts used here are the usual ones. Affine changes with constant Witt coefficients and their affine inverses preserve the upper degree and energy bounds. Substituting $G^2$ doubles the degree of the affected Witt variable term by term and does not increase energy. To see the latter, addition is homogeneous in the slot degrees and a slot $j$ uses only slots $\le j$. In characteristic $p$ split each vector into a sum of shifted Teichmüller vectors. The product of summands at slots $a_1,a_2$ has a single entry $x^{p^{a_2}}y^{p^{a_1}}$ at slot $a_1+a_2$ if this is below $n$, and is zero otherwise. Its energy is $(a_1+a_2)p^{a_1+a_2}$. Addition then gives the asserted energy bound. Multiplication by constants is covered by assigning their variables degree and energy zero after specialization.

## 1. The shared low-degree conditions

Let $\mathcal V$ be the full space with the stated upper degree and energy bounds. In the dual space let $B_i$ be the span of the coefficient functionals in the first bullet that must vanish, indexed by degrees $<Ld$ in $M_i$. This span is independent of the choice of complementary affine form, since its annihilator is independent of that choice. Every pair of distinct marks gives an invertible affine transformation since $p>4$.

Impose $B_0,\ldots,B_4$ in order. The total codimension is the sum of their dimensions minus
\[
 \sum_{i=1}^4 \dim\left(B_i\cap\sum_{j<i}B_j\right). \tag{1}
\]
For each $j<i$, all coefficient functionals in coordinates $(M_i,M_j)$ having both degrees $<Ld$ lie in $B_i\cap B_j$. We lower-bound the rank of these combined lists as $j$ varies.

Fix $i$ and write $U=M_i,V=S$, $V_j=M_j=U+(j-i)V+(j^2-i^2)$. Group monomials in the source by their entire $U$ monomial and the exponent vector of their positive $V$ slots, leaving the base exponent in $V_0$ free. Group target monomials in the same way with $V_j$ replacing $V$. For each group write $u$ for the entire $U$ degree divided by $d$, and $v$ for the positive $V$ degree divided by $d$. Use only groups satisfying the energy bound and $u<L,v<L$. For a group the number of source columns is
\[
 a_0=\lfloor(C-u-v)d\rfloor+1,
\]
and for each of the $i$ target lists there are $a_1=\lceil(L-v)d\rceil$ rows. All these rows are allowed since $2L<C$.

In the inverse transformation every slot of $V$ is a nonzero constant times the same slot of $V_j$, plus an expression involving lower $V_j$ slots and $U$. Order first by the positive $V$ exponents lexicographically starting at the highest slot. A coefficient with unchanged positive exponents can arise only from taking every diagonal term on those slots. For this diagonal part the positive $U$ exponents stay unchanged. The base transformation
\[
 V_0=\frac{(V_j)_0-U_0-(j^2-i^2)}{j-i}
\]
can only increase the $U_0$ exponent. Thus the grouped matrix is block triangular, ordering the $U_0$ exponents in the appropriate direction after the positive exponents.

In each diagonal block the map on polynomials in $V_0$ of degree $<a_0$ extracts the first $a_1$ Taylor coefficients at each point $-i-j$ with $j<i$, up to nonzero scalar factors. These centers are distinct modulo $p$. Its kernel consists exactly of the polynomials divisible by $\prod_{j<i}(V_0+i+j)^{a_1}$. Its rank is $\min(a_0,i a_1)$ in every characteristic here. Choosing a full-rank square minor in each diagonal block and taking their union proves the rank lower bound obtained by adding the block ranks. This reasoning does not require any independence assumption about three different coefficient systems.

Write $X,Y$ for the normalized **positive-slot** degrees of $U,V$ respectively. At fixed positive exponents there are at least $(L-X)_+d$ choices of the $U_0$ exponent in the groups above, where $x_+=\max(x,0)$. For each such choice the rank is at least $d\,b_i(Y)$, with
\[
 b_i(Y)=\min\{i(L-Y)_+,(C-L-Y)_+\}.
\]
Thus (1) saves at least $d^2 S(X,Y)$ per positive exponent array, where
\[
 S(X,Y)=(L-X)_+\sum_{i=1}^4 b_i(Y). \tag{2}
\]

## 2. Dimension and the other constraints

Normalize counts by the number of positive-slot exponent arrays with energy $\le md$, times $d^2$. Use uniform expectation on those arrays. The complete dimension is bounded below by the expectation of
\[
 D_0(X,Y)=\tfrac12(C-X-Y)_+^2
\]
by counting base exponents in a right triangle. For each mark the low-degree cost is bounded above, up to lattice rounding, by the expectation of
\[
 D_1(X,Y)=\int_0^L {\bf1}_{X\le t}(C-t-Y)_+\,dt .
\]
Here $t$ is total degree in $U$ divided by $d$.

After imposing all the low-degree conditions, put $U=G^2$ in a single mark system. In this new expansion use $X,Y$ for the normalized positive-slot degrees of $G,V$. If $t$ is half the normalized total degree of $G$, then $t\ge L$, and $V$ has normalized degree at most $C-t$. To remove an offending term, its base-slot exponent in $G$ must be $<bd$. Thus $2t-X<b$.

### A second interpolation after squaring

Work modulo $G_0^{\lceil bd\rceil}$. Let $\mathcal W$ be the space of possible offending monomials subject to these bounds, energy $\le md$ and even total $G$ degree. The four changes of complementary variable
\[
 V_j=G^2+(j-i)V+(j^2-i^2),\qquad j\ne i,
\]
act invertibly on this space of residue classes. Indeed they preserve the ideal defining the quotient, cannot lower the $G$ degree, and preserve its parity. They cannot increase the degree bound when the $G$ degrees are counted with factor $1/2$, or the energy bound with the ordinary energy weights. The same applies to their inverses. These assertions follow by expressing each change as a Witt affine operation on $(U,V)$ followed by $U=G^2$, leaving existing $G$ factors unchanged.

In each of these four systems all the coefficients with total $V_j$ degree $<Ld$ are already zero on the actual image. Before squaring this is the low condition for mark $j$ in coordinates $(M_i,M_j)$. Substituting for $M_i$ and reducing modulo a power of $G_0$ preserve it. Thus the rank of the remaining contact conditions at $i$ is bounded by the dimension of the common kernel of the four new low-degree coefficient maps on $\mathcal W$.

### Earlier contacts supply additional rows

Impose the five square-contact conditions successively in order $i=0,\ldots,4$, always restricting the source to the common kernel of the preceding conditions. In addition to the four low-degree maps just described, the current image in $\mathcal W$ is killed by the following maps for $j<i$. Change from $V$ to $V_j$, then substitute $V_j=B^2$ with an independent Witt variable $B$, and reduce modulo $B_0^{\lceil bd\rceil}$. Indeed the resulting residue, already taken modulo $G_0^{\lceil bd\rceil}$, can equally be formed in coordinates $(M_i,M_j)$ by first substituting $M_j=B^2$ and reducing, and only then substituting $M_i=G^2$ and reducing. The first of these operations gives zero by the preceding contact at $j$. The two substitutions commute in the two independent coordinates.

Group the source columns by a fixed entire $G$ monomial of normalized half-degree $t$ and fixed positive exponents of $V$ with normalized degree $Y$. For $Y\le C-t$ there are $a_0=\lfloor(C-t-Y)d\rfloor+1$ columns. For all four $j\ne i$ there are ordinary target rows with the same $G$ and positive exponents, and base exponent $r$ in $V_j$ satisfying $0\le r<a_0$ and $r<(L-Y)d$. For each $j<i$ add rows for the contact map to the residue in $B$, with the same $G$ and positive exponents, and exponent $2r+Yd$ in $B_0$, for
\[
 0\le r<a_0,\qquad (L-Y)d\le r<(b-Y)d/2.
\]
Such a row survives since $2r+Yd<bd$. The inputs with lower $r$ are already covered by the ordinary rows.

The selected maps together are block triangular as in §1. In a positive slot $u$ the square of $B$ has the form $2B_0^{p^u}B_u$ plus terms in lower slots, as follows by the shifted Teichmüller product formula. Thus the positive exponent vector can only decrease lexicographically starting at the highest slot, both during the complement change and in squaring. To keep it unchanged, every positive factor must use its diagonal term twice. For the unchanged positive vector, the $G$ monomial remains fixed except that the $G_0$ exponent can increase when expanding the base change with $G_0^2$. The base power $r$ of $V_j$ maps in the diagonal part of squaring to base exponent $2r+Yd$, with a nonzero constant factor. Reduction merely deletes terms with excessive base exponents. Selected rows from distinct groups are distinct since their positive exponents and entire $G$ monomials label them. Consequently the diagonal block for each group again extracts initial Taylor coefficients of the free base polynomial at the distinct centers $-i-j$, up to nonzero scalars. The initial segment lengths may differ by center.

Let
\[
 A_*(Y)=\big((Y+b)/2-\max(Y,L)\big)_+,\qquad
 H_i(Y)=Y+4(L-Y)_++i A_*(Y).
\]
At each of the $4-i$ ordinary centers the number of initial orders before capping at $a_0$ is at least $d(L-Y)_+$. At each of the $i$ remaining centers it is at least $d\max((L-Y)_+,(b-Y)/2)$. These assertions follow by counting all integers from 0 below the respective real thresholds. By Hermite interpolation the rank in the group is at least the minimum of $a_0$ and the sum of these lower bounds. Therefore the number of remaining columns is at most
\[
 d(C-t-H_i(Y))_++1.
\]
This gives the following upper bound on the normalized dimension cost of contact $i$, up to rounding, by taking expectations over the positive exponent arrays.
\[
 D_{2,i}(X,Y)=\int_L^C {\bf1}_{2t<X+b}(C-t-H_i(Y))_+\,dt.
\]
The admissible half-degrees $t$ have mesh $1/d$ because the full degree in $G$ is even. We have dropped $2t\ge X$, which only increases the upper count. The argument never assumes surjectivity onto $\mathcal W$.

It suffices therefore to prove positivity, including rounding errors, of the mean of
\[
 W(X,Y)=D_0-5D_1+S-\sum_{i=0}^4D_{2,i}.\tag{3}
\]
Each of the ten upper counts costs at most $10(C+1)/d$ in additional rounding error. Indeed the sections for the base variable are decreasing in $t$ on the relevant interval, bounded by $C$, over a range of length at most $C$. Endpoint rounding costs at most two mesh intervals, and rounding the free base exponent costs at most one extra lattice point per section. The lower counts require no rounding deduction.

## 3. Continuous volume and the signed grid error

Take cells of widths $jp^j/d$ with lower ends $jp^j I_{\ell j}/d$ for all positive-slot exponents $I_{\ell j}$, $1\le j<n$ and $\ell=1,2$. Their union contains the simplex of nonnegative coordinates summing to at most $m=33$ and lies in the simplex of radius $m+\eta$, where
\[
 \eta=5nq/(2A)<4.2\cdot10^{-6}.
\]
Indeed $\sum_{j=1}^{n-1}jp^j/P\le n\sum_{r\ge0}p^{-r}\le 5n/4$. The excess volume relative to the smaller simplex is at most $\exp(\eta)-1<4.3\cdot10^{-6}$. Define $X,Y$ at continuous points by summing each block with weights $1/j$. Each differs from its value at the cell's lower corner by at most $5q/(4A)<1.3\cdot10^{-7}$.

The function $W$ is Lipschitz in maximum norm with constant below $1200$. In fact $D_0,D_1,S$ have respective bounds on the Lipschitz constant of $2C$, $C+L$, $20L$. Each $H_i$ has slopes of absolute value at most 3 and satisfies $H_i\ge L$. Thus the bound for $D_{2,i}$ is $3.5(C-2L)$ by the length of the relevant interval and the speed $1/2$ of its moving endpoint. The script checks $W>-1100$ on the grid of step $1/2$ on $[0,34]^2$. It uses $g(u)=\tfrac12(u_+)^2$ and the identities
\[
 D_1=(D_0-g(C-L-Y))_+,\qquad
 D_{2,i}=(g(C-L-H_i(Y))-g(C-(X+b)/2-H_i(Y)))_+.
\]
Every point of the enlarged simplex maps inside this square, within $1/4$ of a grid point, so $W\ge-1400$ there.

To check the sign of (3), multiply the discrete sum over arrays by the common volume of a cell and divide by the volume of the smaller simplex. This positive factor permits use of a one-sided estimate on the extra shell. The difference from the continuous mean, in the direction needed for a lower bound and including the rounding errors in §2, costs at most
\[
 1400\cdot4.3\cdot10^{-6}+1200\cdot1.3\cdot10^{-7}+10^{-8}. \tag{4}
\]
For clarity, the contribution from moving each corner within its cell is multiplied by the volume ratio at most $1+4.3\cdot10^{-6}$. The unused slack in $5q/(4A)<1.3\cdot10^{-7}$ absorbs this ratio, since even $1.01\cdot5q/(4A)<1.3\cdot10^{-7}$. The rounding error including that ratio is at most $200(C+1)q/(A\,5^{n-1})<10^{-8}$.

## 4. A joint distribution on the simplex

Add a slack coordinate so the $m$ nonnegative coordinates sum to $m$. Then $X,Y$ have the joint law of the two maxima of disjoint blocks of $n-1$ coordinates on this simplex. To see this, order each block in decreasing order $s_1\ge\cdots\ge s_{n-1}$ and set $s_n=0$. The transformation to $t_j=j(s_j-s_{j+1})$ maps the ordered region onto the nonnegative orthant, has constant Jacobian, and preserves the block sum. In addition $s_1=\sum_j t_j/j$. Symmetry and constant density give the claimed joint law.

Put $F(x,y)=\Pr(X\le x,Y\le y)$ and $F_y(y)=\Pr(Y\le y)$. For $x,y\ge0$ inclusion-exclusion gives
\[
 F(x,y)=\sum_{i,j=0}^{n-1}(-1)^{i+j}
 {n-1\choose i}{n-1\choose j}
 \left(1-\frac{ix+jy}{m}\right)_+^{m-1}. \tag{5}
\]
Each specified intersection translates the simplex by $x$ in $i$ coordinates and $y$ in $j$ others. The marginal uses only $i=0$. All terms are included.

Write $R(z)=\int_0^L\int_0^{z_+}F(x,y)\,dy\,dx$, $z_i=((i+1)L-C)/(i-1)$ and $\Omega_i=\{t\ge L,\ y\ge0,\ t+H_i(y)\le C\}$. The expectations in (3) satisfy
\[
\begin{aligned}
\mathbb E D_0 &=\int_0^C \int_0^{C-x} F(x,y)\,dy\,dx,\\
\mathbb E D_1 &=\int_0^L \int_0^{C-x} F(x,y)\,dy\,dx,\\
\mathbb E S &=10R(L)-\sum_{i=2}^4(i-1)R(z_i),\\
\mathbb E D_{2,i} &=\int_{\Omega_i}H_i'(y)\big(F_y(y)-F(2t-b,y)\big)\,dt\,dy .
\end{aligned} \tag{6}
\]
The first two formulas follow by integrating indicators. For the saving, $b_1(Y)=(L-Y)_+$ and $b_i(Y)=i(L-Y)_+-(i-1)(z_i-Y)_+$ for $i\ge2$. For the last formula, $2L\ge b$ and
\[
 (C-t-H_i(Y))_+=\int_Y^\infty H_i'(y){\bf1}_{t+H_i(y)<C}\,dy.
\]
This follows by integrating the derivative of the left side as a function of $Y$, using that it vanishes for $Y$ large. The factor $H_i'$ can have either sign. On the four intervals with endpoints $0,2L-b,L,b,C-L$ its doubled slopes are $-6,i-6,2-i,2$ respectively, meaning $2H_i'(y)$ takes these four constant values. Each interval cuts the domain into a trapezoid, a triangle or the empty set by intersecting $L\le t\le C-H_i(y)$ with that interval. Endpoints have measure zero. This describes all integrals by polygons with rational vertices.

## 5. Reproducible integration

The script **pairs_check.py** uses only integer arithmetic for all bounds. Floating-point numbers occur only in the printed diagnostics. Every integral of a term in (5) is evaluated over triangles. Use the common coordinate denominator $U=3\cdot10^{10}$, making even the intersection coordinates and the three $z_i$ integral after scaling. For a triangle let $\Delta$ be the absolute determinant of its two edge vectors in scaled coordinates. At its three vertices evaluate the affine function $mU-iUx-jUy$, with $(x,y)$ the CDF arguments, and denote the values in sorted order by $a,b',c$. For a marginal set $i=0$. Define
\[
 f(z)=z^2\left(\frac{z_+}{mU}\right)^{m-1}.
\]
The required integral equals
\[
 \frac{\Delta}{U^2 m(m+1)}f[a,b',c], \tag{7}
\]
where the bracket is the second divided difference. Indeed $f''(z)=m(m+1)(z_+/(mU))^{m-1}$. Integrating the second derivative at a barycentric combination of the three arguments over the unit triangle gives the second divided difference by two applications of the fundamental theorem of calculus. Repeated arguments use $f[a,a]=f'(a)$ and $f[a,a,a]=f''(a)/2$.

In **pairs_check.py**, use the integer denominator $(mU)^{m-1}$, so each initial power is represented exactly. The script rounds divided differences and all subsequent nonintegral quotients outward by integer division and respects signs, including negative slopes, throughout. For every clipped polygon it checks integrality of the scaled intersection coordinate. The continuous lower bound for (3) is greater than $.00973$. The last integer assertion verifies that the lower bound after (4) is greater than $.003$. Run the script with assertions enabled. This proves the stated dimension lemma for all $p>4$.
