# Excluding small polynomial relations in the two coefficients

All logarithms without subscripts are natural. Put $T_0(t)=t$ and $T_{j+1}(t)=2^{T_j(t)}$. Let
\[
 Y_i^2=T+iS+i^2,\qquad i=0,\ldots,4,\qquad
 H=\max_i|Y_i|,\quad h=\log H
\]
be an integer window that is not a sequence of consecutive squares in either direction. Here $T,S\in\mathbb Z$. The proof works with the window in either order by defining $T,S$ in that order.

## Result

For any integer $R\ge 2^{20}$ and real $B\ge0$, if a nonzero integer polynomial of total degree $\le R$ and maximum absolute coefficient $\le e^B$ vanishes at $(T,S)$, then
\[
 \boxed{\quad h\le R^{2^{421}}(R^4+8B).\quad} \tag{A}
\]
In particular, if $0\le c\le (64R^{2^{421}})^{-1}$ and $h\ge R^{2^{422}}$, **no** such relation exists with $B=4ch$.

## Inputs and scope

The argument uses the curve inputs in **01-main/height-v30.md**, §§2–3, of the supplied archive. These include the G7 and G8b assertions on the boundary of rational curves on this particular surface, the [AAC effective Siegel statement](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/logs/EffectiveMordellSharp.lean) in **AllDegrees** over $\mathbb Q$ ([project verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/)), and [Habegger, Quasi-Equivalence of Heights and Runge's Theorem](https://www.math.purdue.edu/~eremenko/Pdf/habegger.pdf), Theorem 2. We treat these results as inputs. This paper argument uses no global surface inequality. It tracks degree and coefficient size separately, so it applies to a different polynomial and a different $B$ at each point.

## 1. Substitution and marked projection

Replace the roots by their absolute values. Write $X=Y_0$ and $Y=Y_1$. For a relation $P$ in the statement, form
\[
 A(X,Y)=P(X^2,Y^2-X^2-1).
\]
The substitution is injective. First make an invertible affine change of the two variables, then substitute their squares. With $m=2R$ one has
\[
 \deg A\le m,\qquad
 \log\|A\|_1\le B+2\log(R+1)+R\log 3\le B+3m,
\]
where $\|\cdot\|_1$ is the sum of absolute coefficients.

Use the degree-eight surface of v30 in projective coordinates $[w:Y_0:\cdots:Y_4]$, given by the three second differences of the squares equal to $2w^2$. On $w=1$ the map to $(X,Y)$ is finite and dominant, with the other three roots satisfying
\[
 Y_i^2=f_i=(1-i)X^2+iY^2+i(i-1),\qquad i=2,3,4.
\]
The equations are monic in the three other roots, so the preimage of $A=0$ has curve components, and $A$ does not vanish identically on the surface. Choose a reduced irreducible curve over $\mathbb Q$ through our point in this section and denote its projective closure by $C$. Its degree $d$ is at most $8m$ by Bézout. It cannot be a signed consecutive line since its given point is nonconsecutive.

At least one of $X,Y$ is nonconstant on $C$. Call it $x$, and call the other $y$, exchanging arguments of $A,f_i$ as needed. Put
\[
 U=8(8m)^2+10,\qquad C_*=U^4,\qquad Z=\sum_{i=0}^4 t^i Y_i.
\]
Choose an integer $1\le t\le U$ such that $x,Z$ generate $\mathbb Q(C)$, $Z$ has the largest pole order among the five roots at every boundary branch, and the two limiting slopes $Z/x$ are distinct in the case of a rational curve with two rational boundary points and distinct images. Here all roots are viewed as functions $Y_i/w$.

For existence, $\mathbb Q(C)$ is a separable extension of $\mathbb Q(x)$ of degree at most $d$ by hyperplane intersection. Each pair of distinct embeddings excludes at most four values of $t$ since the five functions generate the field. There are at most $d$ geometric boundary branches by the degree of the hyperplane section on the normalization, and each excludes at most four values by the leading Laurent coefficient. At a rational boundary image the five homogeneous coordinates have squares in arithmetic progression. The four rational squares theorem forces the progression to be constant, so the image is a sign vector up to scale. Thus $x$ has maximal pole at both such branches, and distinct images give different normalized sign vectors. Equality of slopes excludes at most four more values. In total $4(\binom d2+d+1)<U$. At the integer point we have $Z\ge H$ since all roots are nonnegative.

## 2. Coefficient estimate

Let $V(x,y,Z)$ be the product of the eight expressions
\[
 Z-X-tY-\sum_{i=2}^4 t^i\epsilon_i\sqrt{f_i}
\]
over the independent signs, reducing even powers by the equations. This is monic in $Z$ and has total degree at most eight. Each $f_i$ has coefficient sum at most 19, so charging each radical a factor 5 gives $\|V\|_1\le(1+17 C_*)^8$. The eliminant $J=\operatorname{Res}_y(A,V)$ is nonzero, since over $\mathbb Q(x)$ the roots of $A$ are algebraic and $V$ remains monic in the independent variable $Z$. The polynomial $A$ depends on $y$ because $x$ is nonconstant on $C$.

In the Sylvester matrix there are at most eight rows from $A$ and at most $m$ from $V$. In particular, putting $D=16m$,
\[
 \deg J\le D,\qquad
 \|J\|_1\le W=(m+8)!\exp(8B+24m)(1+17 C_*)^{8m}. \tag{B}
\]
The coefficient of $B$ in $\log W$ is independent of $m$. The primitive irreducible equation $F(x,Z)$ of the projected curve divides $J$ over the integers by Gauss's lemma. The substitution $(x,Z)=(v,v^{D+1})$ preserves its individual coefficients. The univariate degree is at most $(D+1)^2$, the Mahler measure is at most $W$ by multiplicativity and the specialized complementary factor having measure at least one, and the binomial coefficient bound gives
\[
 \log\max|\operatorname{coeff} F|\le L=(D+1)^2\log2+\log W.
\]
Here and below the maximum concerns all coefficients of $F$. For $m\ge2^{21}$,
\[
 U\le513m^2,\quad \log(1+17 C_*)\le40\log m,\quad
 \log((m+8)!)\le4m\log m,\quad (D+1)^2\log2\le201m^2 .
\]
These inequalities in (B) give $L+1\le m^3+8B$, using $\log m\le m$ and $201m^2+324m^2+24m+1\le m^3$.

## 3. Height on each type of curve

The three estimates below are (5)–(7) of v30. We recall why they apply to this projection.

* If the curve is geometrically reducible, its geometric components are Galois conjugate and so are the distinct geometric factors of $F$ by birationality. A rational point belongs to all of them. It is therefore a common zero of $F,F_x$. Both $x,Z$ are nonconstant, so $\operatorname{Res}_x(F,F_x)$ is a nonzero integer polynomial in $Z$. The Sylvester determinant and the elementary root bound give
\[
 h\le\log2+\log((2D)!)+2D\big(L+\log(D(D+1)^2)\big).
\]
* For a geometrically integral curve of genus $g$ let $b$ be the number of geometric boundary branches. These are exactly the poles of $x$ or $Z$ on the normalization, by the pole requirement on $Z$. If $2g+b>2$, the effective Siegel input over $\mathbb Q$ with no finite places inverted gives $h\le D^{2^{420}}(L+1)$ for the integral pair, since $Z\ge H$.
* Otherwise $g=0$ because $b\ge1$. By G7 and G8b the nonconsecutive curve must have two rational boundary branches with distinct rational images. Indeed a single image and a conjugate quadratic pair are both excluded. By our choice of projection the slopes at infinity are distinct, rational and nonzero, and $x$ has maximal pole at both branches. The plane top form is a product, up to scale, of positive powers of the two corresponding linear forms, with both extreme coefficients nonzero. Thus Habegger's Theorem 2 gives $h\le115D^4(\log(2D)+L)$.

The first and third bounds are at most $D^{10}(L+1)$ by $\log((2D)!)\le2D\log(2D)$ and $D\ge 32$. Consequently, since $D=32R\le R^2$ and $m^3\le R^4$,
\[
 h\le D^{2^{420}}(m^3+8B)\le R^{2^{421}}(R^4+8B).
\]
This proves (A). For $B=4ch$ the term involving $h$ on the right is at most $h/2$ under the stated bound on $c$. Thus $h\le2R^{2^{421}+4}<R^{2^{422}}$, proving the exclusion. The argument makes no claim about small relations below that height.
