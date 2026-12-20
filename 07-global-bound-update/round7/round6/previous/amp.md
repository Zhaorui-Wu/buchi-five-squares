# Two derivative orders in the support argument

This paper deduction uses the external inputs in **prior/main.md** and the arguments in **components.md** and **finite-branch.md**. The calculation in **amp_check.py** verifies the numerical estimates. Write $T_0(t)=t$ and $T_{j+1}(t)=2^{T_j(t)}$. The bound from the three-step argument below is
$$ H<T_3(1963). $$
The change of derivative orders gives a bound on the degree of a common squarefree factor independent of the scale $A$ of the original polynomial. The degree of the polynomial itself and the multiplier bounds still depend on $A$.

## 1. A length 18 contact estimate

In **prior/pairs.md** use the parameters
$$
n=18,\quad m=35,\quad q=51/2,\quad C=51,\quad L=10.21,\quad
\sigma=.800514,\quad b_{\rm pair}=\sigma q .
$$
The symbol $b_{\rm pair}$ replaces $b$ in that lemma. Let $A$ be any integer with $2^{45}\le A\le 2^{300}$, for example $A=2^{45}$. As before $P=p^{n-1}$, here $P=p^{17}$. The resulting nonzero polynomial has degree at most $2AP$, energy at most $35AP/q$, degree at least $(L/q)AP$ in the first original Witt variable, and the five square contacts to exponents $\lceil\sigma AP\rceil$.

Here are the checks for the changed constants in the proof of that lemma. In its first two sections $L<b_{\rm pair}\le2L$, $2L<C$, and $b_{\rm pair}<C-L$ as required. The coefficient maps, the two Hermite interpolation arguments and the signed integrand (3) use the same counts with the changed parameters. The simplex has $34$ positive-slot variables and one slack variable. The inclusion-exclusion and polygon formulas (5)–(7) apply with $n=18$ and $m=35$. The function **certify** in **amp_check.py** repeats the integral certificate with the common coordinate denominator $3\cdot10^{10}$, checking exact divisions at clipped polygons and rounding the integrals outwards. It proves a lower bound greater than $10^{-5}$ for the continuous mean.

For the error estimate the signed integrand is always at least $-5C^2\ge-14000$, since the ten subtracted terms each have size at most $C^2/2$ and the other terms are nonnegative. Its Lipschitz constant in maximum norm is at most
$$
2C+5(C+L)+20L+(35/2)(C-2L)<2800
$$
by the same slopes as in §3 of **prior/pairs.md**. The shell width $\eta=5nq/(2A)$ is less than $10^{-10}$, so the relative excess volume is bounded by $2\eta$ and the volume ratio is less than 2. The change in either coordinate from the cell corner is at most $5q/(4A)<10^{-12}$. The rounding error including the volume ratio is bounded by $200(C+1)q/(A5^{n-1})<10^{-10}$. Thus the total downward correction is at most
$$
14000\cdot2\cdot10^{-10}+2800\cdot2\cdot10^{-12}+10^{-10}.
$$
The script checks that the margin after this correction exceeds $7\cdot10^{-6}$. Checking the smallest $A$ suffices because the continuous estimate is independent of $A$ and each error bound decreases with $A$. These bounds prove the contact estimate for every prime $p>4$.

## 2. Using different orders for removing slots and bounding the degree

All normalized slot degrees and derivative orders below are measured in units of $P$. Set
$$
\begin{aligned}
R&=2^{1104},&
\Gamma&=\lceil (2+70/51) A\rceil,&
g_0&=337255/10^5,\\
\Delta_0&=\lceil A/2^{40}\rceil,&
\Delta_1&=\lceil24965 A/10^9\rceil,&
m_*&=\lceil734 A/10^9\rceil,\\
e_0&=\lceil g_0\,2^{40}\rceil=3708157940256,&
e_1&=\lceil g_0\,10^9/24965\rceil=135092.
\end{aligned}
$$
Then $\Gamma+1\le g_0 A$, $0<\Delta_i\le\Gamma$ and $\Gamma+1\le e_i\Delta_i$ for $i=0,1$.

The precise AAC inputs here are **PrimeIsAlgClosedCondition_5** and **PrimeInfiniteCondition_4** in [FactorialConditionMonicCondition.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/FactorialConditionMonicCondition.lean#L23-L56), with the concrete proofs specified in §1 of **prior/partial-elimination.md**. In those two types the natural parameters $\gamma,\delta,e$ are universally quantified. In both types the size hypotheses are $0<\delta\le\gamma$ and $\gamma+1\le e\delta$. With $d$ slots outside the current downward closed support $S$, the first input additionally requires $d!e^{d+1}\le p$. In the notation $J_c(F)$ of that note, the conclusions we use are as follows.

* A nonzero element of $J_c(F)$ supported on $S$ guarantees a nonzero element of $J_{c+2\delta}(F)$ after removing one permitted positive slot.
* Given a nonzero element of $J_c(F)$ supported on $S$, there are an integer $\rho>0$ and a nonzero element of $J_{c+\delta}(F)^\rho$ supported on $S$ of normalized degree at most $\gamma d!e^d\rho$.

The hypothesis about support in the second assertion only requires existence at the given $c$. It retains no value of $\delta$ from the earlier removals.

Homogenize the contact polynomial on three Witt vectors by **prior/energy.md**, so $F$ is homogeneous of degree $\Gamma$. Begin with $c=0$ and remove the 34 positive slots of the two original vectors as in **prior/partial-elimination.md**, using $\gamma=\Gamma,\delta=\Delta_0,e=e_0$ each time. For $p>R^2$ all the prime conditions hold since
$$ d!\, e_0^{d+1}\le 33!\,e_0^{34}<R^2\qquad(0\le d<34). $$
Keep both base slots and all slots of the homogenizing vector. The conclusion is the required support assertion at $c=68\Delta_0$. Now use the **second** input with $\gamma=\Gamma,\delta=\Delta_1,e=e_1,d=34$. This yields the asserted power-ideal element with degree bound $\Gamma\,34!\,e_1^{34}\rho$. Apply **PrimeIsAlgClosedCondition_6** of [ArithmeticCondition.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/ArithmeticCondition.lean#L83-L87) in $3n=54$ slots exactly as before. We obtain a nonzero element of $J_\lambda(F)$ supported on those remaining slots with normalized degree at most $\kappa$, where
$$
\lambda=68\Delta_0+\Delta_1,\qquad \kappa=56\Gamma\,34!\,e_1^{34}.
$$

Homogeneity permits multiplier degrees at most $\kappa$ as in §1 of **prior/partial-elimination.md**. The generic unit specialization and the derivative transfer of **prior/energy.md** increase the multiplier bound by at most $\lambda$. The residue-pair extraction costs at most 2 in derivative order. Consequently there is a nonzero ordinary eliminant on the two base slots raised to $P$, with the following common bounds
$$
E_*=\kappa+\lambda+2,\qquad \deg B_0\le E_*,\qquad
\deg Q_i\le E_*,\qquad \operatorname{ord}D_{I_i}\le\lambda+2
$$
in an identity $B_0=\sum_i Q_i D_{I_i}f$.

## 3. Derivatives and a degree bound independent of $A$

For the actual first-step pair divisors put $b=\lceil4A/5\rceil+1$. The inequality needed in the discrepancy argument is
$$
\sigma A-20(\lambda+2+m_*+1)\ge b .
$$
Indeed $\lambda+2+m_*+1\le(68/2^{40}+25699/10^9)A+73$, and $b\le(4/5)A+2$. The certificate checks these constants at $2^{45}$. As $L/q\ge 2/5$, the cost margin in §3 of **prior/main.md** is at least $4-12b/h>1$ at the heights used below. That proof applies with scaling exponent $n+2=20$, hence all derivatives up to order $\lambda+2+m_*$ of all the length 18 contact polynomials are in $N_1$. Substitution multiplies degrees by at most three, and the previous $9R$ degree allowance suffices since $2A<R$.

Use the full bounded space $\mathcal B_p$ from **finite-branch.md** with the contact class of §1 above, replacing $E$ by $E_*$ and 67 by $\lambda+2$. It is nonzero by §2. Use its Hasse derivatives through ordinary order $m_*$ in place of 73. Their representations still have multipliers of degree at most $E_*$ and first-step members as generators. This follows by extracting base increment exponents $(iP,jP)$ with $i+j\le m_*$ and using the product rule and associativity of Witt addition exactly as in that note.

Let $G$ be the gcd of the nonzero elements of their span. A nonconstant irreducible factor of $G$ has multiplicity at least $m_*+1$ in every nonzero element of $\mathcal B_p$, by the Hasse argument of **finite-branch.md**. Here $p>E_*$, so a nonconstant irreducible factor has at least one nonzero first partial. Since $\lambda+2\le A$, the following inequalities hold
$$
E_*\le (56g_0\,34!\,e_1^{34}+1)A<R,\qquad
\deg\operatorname{rad}G\le\left\lfloor\frac{E_*}{m_*+1}\right\rfloor\le D,
$$
$$
D=\left\lfloor\frac{56\cdot337255\cdot10^4\cdot34!\cdot135092^{34}+10^9}{734}\right\rfloor.
$$
The strict inequality with $R$ is checked at $A=2^{300}$. The final $D$ has 736 bits. In particular increasing $A$ in the stated range requires no increase in the number of moment labels.

## 4. The three-step test

Use the argument of **components.md**, with the first-step changes just made. In that argument the ordered labels $(x,y)$ still refer to the two original coefficients of the window, the larger absolute value first. The first 42 labels and 20 equations are unchanged. For the two later steps use exactly
$$
\begin{aligned}
B&=2^{737},& c&=B^{-2^{422}},& W&=R/c,& k&=W^{40},\\
M&=8(D+2)^2,& J&=16Mh,&
N&=W^6,& g&=N-2R^2+1,\\
j_*&=W^{16},& K&=W^{24},&
s&=3,& a&=44+(2D+1)(2D+2).
\end{aligned}
$$
Here $B$ is the prescribed power-of-two radius for $2D$, and $p>k>R^2$ gives the prime requirement of §2. The moment equations, their invertible determinant and the bound on its excluded height in §4 of **components.md** work unchanged for this $D$. They use **prior/moving_avoidance.md**. The middle cap is $N(M-c)+4R^2$ and the last cap is $K(w_x+w_y)-1$, in units of $h$. The powers of the two divisors are $g$ and $K$. All logarithmic gaps are at least $h/J\ge1/k$ in the criterion's units.

To spell out the contradiction, the bounded localized set $\mathcal Q$ of §6 of **components.md** contains all the above nonzero Hasse derivatives with witness 1. Its gcd therefore divides $G$. Every irreducible factor of that gcd through the evaluation point has degree at most $D$. For each such factor $C_i$ of a fixed $B_0$, with multiplicity $m_i$, the moment row argument gives $(B_0/C_i^{m_i})V_i^N\in N_2$, where $V_i$ has degree at most one and evaluates nonzero. This uses only $m_i\le E_*<R$ and the bounded representation of $B_0$. It places $B_0/C_i^{m_i}$ in $\mathcal Q$, excluding $C_i$ from its gcd. Thus no irreducible factor of that gcd can pass through the evaluation point.

The single bounded projection of §6 of **components.md** now applies with the product of at most $R+1$ witnesses and an ordinary univariate factor of degree at most $R^4$. All factors of the gcd are away from the target. The univariate factor is separated for gap $R^{-4}$ since $w_x\ge1$. In that argument the bound $d_0=k/2+(R+1)W^7+2R^4$ and all degree and cost checks are unchanged. Section 3 of that note gives the contradiction at the last step. In particular the rank test is used on individual factors and never needs a choice of the eliminant before the prime.

Finally **amp_check.py** evaluates the integer logarithm bounds of §7 of **components.md** with $n=18$, $s=3$ and the above $a,k$. It verifies that the binary length of $F_{\log}+2$ is 1963 and $2^{1963}>737\cdot 2^{426}+2$. Hence $H\ge T_3(1963)$ implies both $h>F$ for the AAC criterion and $h>B^{2^{426}}$ for the moment construction. This proves the stated bound under the same external inputs as the three-step test.
