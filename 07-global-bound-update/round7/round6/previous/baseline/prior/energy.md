# Homogenizing with the energy bound

This optional refinement replaces $\gamma=n k_0$ in **partial-elimination.md** by
$$ \gamma=\left\lceil (2+(2n-1)/q)A\right\rceil . $$
Here $k_0=2A$ and the input has weight at most $2AP$ and energy at most $(2n-1)AP/q$. All other uses of $\gamma$ in the three support lemmas and in the factorial expression use this new value. We give the two changes needed so the transfer does not depend on a stronger statement of the source lemmas.

## Homogeneous representative

Work over the same algebraic closure with $Z_0$ inverted. Define
$$ F(X,Y,Z)= Z_0^{\gamma P} f(X/Z,Y/Z), $$
where division inside the arguments uses the Witt ring. This is a polynomial. On coordinates through level $j$ write $W=Z-[Z_0]$, where square brackets denote the Teichmüller lift. Then
$$ X/Z=\sum_{a=0}^j (-1)^a [Z_0]^{-a-1} W^a X $$
in that truncated ring because $W^{j+1}=0$. In a summand, slot $s$ has denominator dividing $Z_0^{(a+1)p^s}$ since multiplication by a Teichmüller scalar scales each slot separately. Homogeneity of Witt addition gives a common denominator $Z_0^{(j+1)p^j}$ in slot $j$. The same holds for $Y$. Thus on each monomial the total exponent needed is bounded by its weight plus its energy, at most $\gamma P$. This proves polynomiality. Simultaneous Teichmüller scaling of all three inputs leaves the quotients unchanged and scales $F$ by the $\gamma P$ power, hence $F$ is weighted homogeneous. It is nonzero by evaluation at $Z=1$. Also $F(zX,zY,z)=z_0^{\gamma P}f(X,Y)$ for units $z$, which suffices.

Use the support lemmas and generic specialization in **partial-elimination.md**, with this $\gamma$. It remains to check the cost of dehomogenizing the derivatives.

## Derivative transfer at the unit

In the formal increment ring take Witt increments $U,V,W$ about $(X,Y,1)$, so $1+W$ is a unit. In the first argument the Witt displacement is
$$ (X+U)/(1+W)-X=(U-XW)/(1+W), $$
and analogously for $Y,V$. In slot $j$ its increment order is at least $p^j$ and its coefficient degrees in $X$ are at most $p^j$. Indeed the numerator has these bounds by the separate homogeneity of Witt multiplication and joint homogeneity of addition. Multiplication by the inverse of $1+W$ preserves them by homogeneity in the numerator and nonnegative increment orders of the inverse. The outside factor $(1+W_0)^{\gamma P}$ costs no degree in $X,Y$.

Consequently each derivative of $F$ of weight $w$ at $(X,Y,1)$ is a combination of derivatives of $f$ of weight at most $w$, with coefficient degrees at most $w$. This follows by inserting the two displacements into the Witt translation expansion of $f$ and extracting the specified coefficient. It replaces the invocation of **finsuppBound_4** in the partial argument. The final extraction on base slots is unchanged.

The resulting threshold for this variant is
$$ E_*=(3n+2)\gamma (2n-2)!(\gamma+1)^{2n-2}+4n .$$
It controls the prime threshold as well as both normalized degree bounds. The derivative order is at most $(4n-1)P$. This refinement is a paper argument. The direct version using **factorial-elimination.md** needs neither it nor partial elimination.
