# Finite threshold for the integer prime-vanishing criterion

This paper calculation concerns the cost of one specific external theorem. It does not establish the polynomial membership in the subspace called **null** needed in a particular application.

## Exact input

All paths below are relative to [AAC project 06, revision 91ea0fd9](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P). In **AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean**, the theorem **Arithmetic.AbcPolynomialMethod.cardConditionArithmetic_2** has no extra hypotheses. Its type is **RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7)** inside namespace Arithmetic. It is important to use the indicated towerConstantsSize rather than the similarly named function in RationalAbc.

Unfold **UniformCriterionBudget** in **AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean**. For three finite types $\iota,\kappa,\phi$ each of cardinality at most $a$, $0<a\le k$, $0<n\le k$ and $s\le k$, one gets **IntegerPrimeVanishingCriterion** for $n,s,k$ with both $J_0$ and $Q$ equal to the same natural number $F(a,s,n,k)$ defined below.

The exact additional requirements of that criterion in **AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean** are as follows. Let $\lambda(z)=\log\max(1,|z|)$ for integers, with natural logarithm here. The real $J$ satisfies $J_0\le J$. There are an integer tuple $z$, integer polynomials $\rho_i,u_{jf}$, natural exponents $g_{jf}$, real weights $\tau_l,\gamma_j$ and an integer $M$.

* For all $l$, $\lambda(z_l)\le\tau_lJ$ and $\tau_l\le1/4$.
* Every $\rho_i$ has degree at most $k$, every coefficient $b$ satisfies $Q\lambda(b)\le J$, and $\rho_i(z)=0$.
* For each $0\le j<s$, every $u_{jf}$ satisfies the same degree and coefficient bounds, $g_{jf}\le k$, $u_{jf}(z)>0$ and $\lambda(u_{jf}(z))\le J/4$. The values at each fixed $j$ are pairwise coprime as $f$ varies. The inequalities are $0\le\gamma_j$ and $\gamma_j+1/k\le\sum_f g_{jf}\lambda(u_{jf}(z))/J$.
* $M\ne0$ and $\lambda(M)\le kJ$.

Then some prime $p>k$ not dividing $M$ gives vanishing for every member of the indicated depth-$s$ **null** subspace at the Witt evaluation of $z$. The statement supplies one such prime. Its subspace uses the displayed powers of **grpOver** and the exact intersection and product operations of **RulesDep.lean**. Replacing both $J_0,Q$ by a common larger bound makes all input requirements at least as strong.

## Explicit cost

Write $T_0(t)=t$, $T_{i+1}(t)=2^{T_i(t)}$. For the application use $n=17$, $s=2$, $a=10R^2$, $R=2^\ell$, $k=R^{2^{422}}$. The letter $c$ in the following formula is local and unrelated to the lattice savings parameter.
Here and in the rest of this estimate use binary logarithms, written $\log_2$. The following is the full cost expression. Its outer step and $U$ are **arithmeticInProof_16** and **towerConstantsSize_2** of **TripleLogb.lean**. The middle steps are in **AbcPolynomialMethod/TowerConstants/DepthCondition.lean**. The innermost $L$ is **arithmeticInProof_7** from **AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean**. For its exponent, **ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean** defines **maxInProof_5** as $84n+94+\operatorname{maxInProof\_2}(2000,n)$, where **ResidueGeometry/PrimeErrorTerms/PrimesErr.lean** gives $\max(n,10,2000)=2000$.

$$
\begin{aligned}
k'&=1000k^8,\quad c=7\cdot10a,\quad d=cn,\qquad Z=2k'+2,\\
U&=Z^{22d+40},\qquad E=Z^{20},\\
v&=2\left\lfloor\sqrt{\lfloor\log_2(6d)\rfloor+1}\right\rfloor+3,\\
W&=4\cdot2^{c(\lfloor\log_2 n\rfloor+2)n^2v^2}
       (128n^3v^2d^4E^4)^d,\\
m&=(U+1)W^2,\\
L&=\left((100m^3)^{200}3^{100n^2}\right)^{530(84n+94+2000)},\\
F(a,2,n,k)&=\left(10^4k^8\left((L+1)U+1\right)\right)^2.
\end{aligned}
$$


## Integer check at length 17

The routine **criterion** in **scales.py** first forms $a,c,d,v$ exactly. For positive integers the Python bit length is one plus the floor of the binary logarithm. From its variable K onward the uppercase variables represent **upper bounds on binary logarithms** of the corresponding quantities. K is exact for $k$. For $Z$ use $2000k^8+2<2^{12}k^8$. For $U,E,W$ multiply logarithms by integer exponents, using bit length to round the finite prefactor within the power in $W$ upward. For $m$ bound $\log_2(U+1)$ by $1+\log_2 U$. For $L$ use $100<2^7$ and $3<2^2$. The last line for $F$ uses $10^4<2^{14}$ and $(L+1)U+1\le4LU$.

In every one of the six cases the final upper bound on $\log_2 F$, plus 2, has bit length $2\ell+488$. Thus $H\ge T_3(2\ell+488)$ gives $h=\log H>F$ and $h>R^{2^{600}}$. This verifies only the numerical budget. The construction of the criterion's inputs and the two subspace inclusions are separate arguments in **main.md**.
