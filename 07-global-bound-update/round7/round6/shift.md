# One shifted modulus suffices for the moment test

This is a paper improvement of the three-step argument of **main.md**, using its length-18 projected-component bound and the same moving-curve input as **components.md**. The change is unconditional relative to these inputs. It reduces the moment labels from quadratic to linear in the individual degree cutoff. In the stated specialization it gives the candidate bound $H<T_3(857)$. It does not make the search feasible.

## 1. A shifted divisor with no short relation in the other variable

Use the ordered coordinates $x,y$, $H^2/6\le |x|\le H^2$, $1\le |y|\le H^2$, $h=\log H$ of **components.md**. The two coordinates are the two integer parameters of the five squares in either order. For the lemma take
$$
 D\ge 1,\qquad B\ge\max(2^{20},16D),\qquad
 c=B^{-2^{422}},\qquad h>B^{2^{426}},
$$
with $B,D$ integers. Assume the estimate (A) of **moving_avoidance.md** at radius $B$.

**Lemma.** For some integer $1\le a_0\le 12D$, the positive integer $t=|x-a_0|$ satisfies
$$
 t\nmid P(y)
$$
for every nonzero integer polynomial $P$ of degree at most $2D$ with coefficients of absolute value at most $\exp(4ch)$.

Suppose otherwise. For every $i=1,\ldots,12D$ let $t_i=|x-i|$ and choose one such nonzero $P_i$ with $t_i\mid P_i(y)$. Seek a polynomial $Q(X,Y)$ of total degree at most $8D$ and univariate polynomials $U_i(Y)$ of degrees at most $6D$ such that
$$
 Q(i,Y)=P_i(Y)U_i(Y)\quad(1\le i\le 12D).
$$
There are $12D(8D+1)$ homogeneous linear equations. The number of unknowns is $\binom{8D+2}2+12D(6D+1)$, greater by $8D^2+12D+1$. A nonzero solution necessarily has $Q\ne0$ since every $P_i$ is nonzero.

There is such an integral solution with log-plus coefficient bound $L=B^4(1+4ch)$. Indeed the matrix has rank $r<B^2$, and coefficients bounded by $\exp(8D\log B+4ch)$. Choose a full-rank $r$-minor and one extra column. Cramer's rule after clearing that determinant gives a kernel vector with entries bounded by $r!\exp(r(8D\log B+4ch))$, which suffices. The rank-zero case uses a coordinate vector.

Now $Q(x,y)$ is divisible by all $t_i$. Pairwise gcds divide $|i-j|$. Hence
$$
 \log \operatorname{lcm}_i(t_i)
 \ge \sum_i\log t_i - \sum_{i<j}\log |i-j|
 \ge 18Dh - B^2\log B.
$$
The first inequality follows at each prime by retaining the largest valuation and bounding all others by pairwise minima. We used $|x|-12D>H^{3/2}$. But
$$
 \log\max(1,|Q(x,y)|)\le 16Dh+L+2\log B
 <18Dh-B^2\log B,
$$
since $L<h/2$ and $h>B^{2^{426}}$. Consequently $Q(x,y)=0$. The moving-curve estimate gives
$$
 h\le B^{2^{421}}(B^4+8L)
 =9B^{2^{421}+4}+32B^{2^{421}+4}ch < h,
$$
a contradiction. This proves the lemma. The shift depends only on the integer input and precedes the choice of prime. No list of shifts or interpolation coefficients enters the prime criterion.

## 2. Univariate moments

Set $l=2D+1$, $z=(1,y,\ldots,y^{2D})$, and use the lattice
$$
 \Lambda=\mathbb Z z+t\mathbb Z^l .
$$
Its dual consists of $b/t$ with $b\in\mathbb Z^l$ and $t\mid b\cdot z$. The lemma says its first minimum exceeds $\exp(4ch)/t$. Minkowski's second theorem for the lattice and its dual, using the inscribed cube in the unit ball, bounds the product of all paired Euclidean minima by $l^l$. Each paired product is at least 1 by dimension and integrality of the dual pairing. Thus there are $l$ independent vectors of norm at most $l^l t\exp(-4ch)$.

The polynomial $\det(v_{i+j})_{0\le i,j\le D}$ is nonzero since setting $v_D=1$ and all other entries zero gives an anti-diagonal permutation matrix. After the independent change of variables it is still nonzero and has degree $D+1$. By univariate interpolation in succession there is a combination of the independent vectors with coefficients in $\{0,\ldots,D+1\}$ giving a nonzero determinant $\Delta$. Therefore one obtains integers
$$
 v_j=u y^j+t w_j\quad(0\le j\le2D),\qquad
 0\le u<t,\quad |v_j|\le t\exp(-2ch),\quad |w_j|\le1+|y|^j,
$$
using $l^{l+1}(D+1)<\exp(2ch)$. In particular all these data precede the prime.

## 3. Prime test

Keep $R=2^{1104}$ and $D$ of **main.md**, so $D<2^{367}$. Put
$$
 B=2^{371},\qquad W=R/c,\qquad k=W^{40},\qquad M=8(D+2)^2,
 \qquad J=16Mh,\qquad a=44+2(2D+1).
$$
Use the preceding $c$, length 18 and depth three. The integer check in **shift_check.py** gives upper-bound bit length 857 and $2^{857}>371\cdot 2^{426}+2$. Therefore $H\ge T_3(857)$ implies $h>F$ for the criterion and $h>B^{2^{426}}$.

Add the $a-42$ labels $t,u,v_j,w_j$ and the exact equations above, together with $t=\sigma(x-a_0)$, where $\sigma=\operatorname{sgn}(x-a_0)$. There are $20+l+1\le a$ equations. Their degrees are at most $2D+1$, and all coefficients have log-plus height $\le\log B<J/F$. The positive divisor $t$ has weight $w=(\log t)/h\in[3/2,3]$. New labels have weight at most $4D+1$, within $J/(4h)$ and $4M$. Use exclusion integer $xy t\Delta$, whose log-plus height is at most $7h+\log((D+1)!)+3(D+1)h<kJ$. This also allows the extra exclusions of **components.md** if required.

In the middle step keep $N=W^6$ and $g=N-2R^2+1$. Use the positive divisor label $t$ to exponent $g$ with the usual padding, changing the cost cap to
$$
 N(w-c)+4R^2 .
$$
The slack $Nc-(2R^2-1)w-4R^2$ exceeds 1. All remaining steps and caps are those in **main.md** with the new $W$.

At the supplied prime denote powered base slots by capitals $X,Y,\mathsf T,U,V_j,\mathsf W_j$, with $\mathsf T$ here standing for the label $t$. Let $C(X,Y)$ be any irreducible factor of the ordinary eliminant $B_0$ through the evaluation point with $\deg C\le D$. The polynomial $C(a_0,Y)$ is nonzero, since otherwise $X-a_0$ divides $C$, but $p\nmid t$. Write
$$
 C(X,Y)=\sum_{j=0}^D \lambda_jY^j+(X-a_0)A(X,Y),\qquad \deg A\le D-1.
$$
Since $p\nmid\Delta$, some $0\le i\le D$ gives $L_i=\sum_j\lambda_j V_{i+j}$ nonzero at evaluation. The exact equations in powered slots give, modulo discrepancies,
$$
 L_i= U Y^i C(X,Y)
    +\mathsf T\left(\sum_j\lambda_j\mathsf W_{i+j}-\sigma UY^i A(X,Y)\right).
$$
The omitted discrepancy terms come directly from the moment equations and $\mathsf T-\sigma(X-a_0)$. All product degrees are at most $2D+1$ in normalized units.

Now $L_i$ has degree 1 and cost at most $w-2c$. With $m_C$ the full multiplicity in $B_0$ and $J_C=B_0/C^{m_C}$, expansion gives
$$
 J_C L_i^N\in N_2 .
$$
Terms with discrepancies are absorbed, terms with $m_C$ copies of $C$ restore $B_0$, and all other terms have at least $N-m_C+1\ge g$ copies of the divisor. The bound $5R^2+(2D+1)N<k/2$ suffices for multipliers. The cost is at most $2R+N(w-2c)$, below the cap. Thus $L_i^N$ is the required nonvanishing witness for $J_C$, with degree $W^6$.

The bounded projection, the hypothesis for the projected-component estimate, and the last geometric-series step of **main.md** use only these witnesses and the size bounds on all labels, with $W>R^{10}$. They are unchanged. In particular no irreducible factor through the target of degree at most $D$ can survive, and the projected-component estimate puts every relevant factor within that cutoff. This proves the claimed conditional-on-inputs bound.

## Scope

The shifted-modulus lemma is independent of the contact and projected-component arguments. For any other ordinary degree cutoff it gives the same linear number of moment labels, provided the moving-curve estimate holds at radius at least $16D$ and the numerical budgets are adjusted. Its use of small polynomial avoidance is essential here. The saving arises from reducing the ordinary relation along one vertical line before forming moments and proving that at least one such line gives the necessary dual-lattice estimate.
