# A finite Euler-operator test for integrality

This supplementary note gives a linear test for regularity at every place
over a given point. It uses differentiation and reduction in a power basis,
without computing expansions of the individual branches. The test does not
bound the heights of local coefficients. It is independent of the proof of
the integer Büchi height bound and is not part of the Lean audit.

## Criterion

Let $k$ be algebraically closed of characteristic zero and let
$P\in k[t,W]$ be monic in $W$, irreducible of degree $a\ge1$ in $W$.
Write $L=k(t)[w]$ with $P(t,w)=0$. Fix $\alpha\in k$ and put

$$
 Z=t-\alpha,\quad E=Z\,d/dt,\quad
 M=1+\operatorname{ord}_\alpha\operatorname{disc}_W(P),\qquad
 T_\alpha=\prod_{j=0}^{aM-1}\prod_{d=1}^{a}(dE-j).
$$

Here the operators are composed, and the derivation extends uniquely
to $L$. For $h\in L$, reduce in the power basis:

$$
 T_\alpha h=\sum_{i=0}^{a-1}r_i(t)w^i.
$$

Then $h$ is regular at every place over $\alpha$ if and only if each
$r_i$ is regular at $\alpha$.

## Proof

At one such place write $Z=\pi^e b$ for a uniformizer $\pi$, a unit
$b$ and $1\le e\le a$. For a nonzero current input $f=\pi^l c$
with $c$ a unit, differentiation in $k((\pi))$ gives

$$
 \frac{(dE-j)f}{f}
   =d\,\frac{l+\pi c'/c}{e+\pi b'/b}-j.
$$

No factor decreases order. A pole retains exactly its order, since
$dl/e-j$ cannot vanish for $l<0$. Starting with a regular input,
process the commuting factors in rounds of increasing $j$.
At the start of round $j$ the order is at least $j$. If it is still
$j$ when $d=e$, that factor raises it; the zero output is harmless.
At the end it is at least $aM$.

Let $R=k[t]_{(Z)}$ and $q=Z^{-M}T_\alpha h$. If $h$ is regular
above $\alpha$, then $\operatorname{ord}(q)\ge(a-e)M$ at each place of index $e$.
Thus $q$ is integral over $R$ by the valuation criterion. So
$\operatorname{Tr}_{L/k(t)}(qw^j)\in R$ for $0\le j<a$. The matrix
of traces of $w^{i+j}$ has determinant $\delta=\operatorname{disc}_W(P)$.
Cramer's rule puts every power-basis coefficient of $\delta q$ in
$R$. Since $Z^M/\delta\in R$, this also holds for $T_\alpha h$.

Conversely, regular coefficients imply regularity of $T_\alpha h$
above $\alpha$ by integrality of $w$. Any pole of $h$ would have
survived every factor, a contradiction.
