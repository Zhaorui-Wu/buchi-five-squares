# The physical elliptic residual reaches the three translated-modulus cutoffs

Synthesis, 20 December 2026. Read as an upper-height deduction on the integer five-square test conditional on its named inputs. None of the three thresholds is a practical enumeration bound; none proves absence of nonconsecutive windows in the finite remainder. These are not formal Lean theorems about Büchi. The underlying arithmetic-geometric results are separate from our paper deductions.

For the shifted test see ../main.md, §§1–3. The new step (companion parts I and II) bounds the height of the physical genus-one component directly by applying the published project-11 genus≥2 theorem on a *rational* auxiliary curve. It uses the earlier explicit integral-cubic/degree-24 good-prime construction. It does not invoke project 03 or 06 for this new genus-one height ending. It does retain other named inputs, e.g. the small-degree rational-branch and earlier contact geometry, where expressly needed.

Put b=ceil(log₂(16D)), B_s=2^b, B=256D, k=R^100/c, R=2^1104 and a=46+4D (+25 for three rates); c=2^(−C). If all candidate shifts fail, the true nonzero polynomial of degree at most 8D and coefficient-log budget B_s⁴(1+4ch) produces a physical projection with plane degree bound B and
    λ≤(16D)³+8B_s⁴+32B_s⁴ch.
In the elliptic case the new bound h≤𝒦 λ+𝒵 has
    𝒦=B²⁵²(24000B)^(2·10⁹),  𝒵=(24000B)^(4·10¹⁶).
The already archived direct high-genus bound and the rational normalization/fixed closed-pole-binary-degree branches have smaller slope ≤(15B)^(2·10⁹+100); their additive terms are bounded by (15B)^(4·10¹⁶+10) and, in the Hessian degree-three case, by a contribution whose binary logarithm is <2^210+log₂(24B). Singular/reducible/intersecting models and positive multiple boundary-orbit cases also stay within the earlier (smaller) coefficients. A short 2-torsion abscissa is handled by B⁷²λ. These branches are not replaced by a hypothesis that every curve is genus one.

Let
    Klog=252 ceil(log₂ B)+2·10⁹ ceil(log₂(24000B)),
    C=12+4b+Klog,    log₂k=110400+C.
Thus 32B_s⁴c𝒦≤1/128. Fix c,k, all label and degree counts before h or a prime. For H≥T₃(t), using natural logs h=log H, one has log₂h>2^t−1. The reproduced source arithmetic is:

| first-step eliminator | D bits | b | C | sufficient t |
| --- | ---: | ---: | ---: | ---: |
| previously audited n18 | 367 | 371 | 778000095996 | **461** |
| m=1 | 217 | 221 | 480000057596 | **311** |
| m=3, with 25 extra labels | 190 | 194 | 426000050684 | **284** |

The first row is independent of the new m=1 and m=3 eliminators. The second/third rows require the corresponding first-step contact, energy and generic-lift arguments, including the nilpotent adjustment in the third. Different regimes may use different primes; each individual proof keeps precisely one prime throughout. The optional two-step condition at a different prime is untouched and remains separate.

The historical calculation checks (i) the fixed arithmetic criterion’s source ceiling for h, (ii) 2^t−1>Klog+max(3ceil log₂(16D),4b+3)+14, (iii) > 4·10¹⁶ ceil(log₂(24000B))+10, and (iv) > (4·10¹⁶+10)ceil log₂(15B)+10 and >2^210+ceil log₂(24B)+10. All slope times the h-dependent part and all additive terms therefore give a strict contradiction. Increasing the project-11 degree from B to 1600B does increase the unrounded height threshold, but not the displayed integer t; this is why these match the earlier NOT-global “necessary elliptic” rows. In contrast the intermediate bounded-field/coarser-degree variant has respective ceilings 464/314/287. Earlier degree-24 sextic and integral-cubic alternatives remain independent fallback routes.

The original old sufficient h>B_s^(2^426) applied in the *previous* shifted-divisor avoidance and to coarse lattice margins. It is no longer used; the first row incidentally exceeds it but the last two do not. Here are the direct replacements:
1. The ceiling checks 2^t−1>C+100·1104+4, hence ch ≫R^99 and h≫ch. (One may use ch>R^100·16 literally.) It implies all elementary first-mark height floors (in particular 12b_first/h<1 with b_first≤2^200), |x|≥H²/6, and 12D<|x|−H^(3/2).
2. The interpolation lcm contradiction needs B_s⁴(1+4ch)+B_s²log B_s+2log B_s<2Dh. We have 4B_s⁴c≤1/1024 and the fixed parts <h/4 at the stated heights. Moving-avoidance is supplied by the new all-genus proof above, not by a cross-prime transfer or the h>B_s^(2^426) argument.
3. The Hankel grid needs (2D+1)^(2D+2)(D+1)<exp(2ch), true since its natural log <R² and 2ch>R^100. The excluded determinant/product cost, middle gap and localization/last-stage degrees need only 0<c≤1, D<R and k=R^100/c; the previous shifted argument's inequalities continue after cancelling 1/c. The first family cost and generic lift after selection have the elementary h/loss and p>k>R^40 bounds, not the discarded two-dimensional-lattice floor h>R^(2^600). Nothing here uses a global criterion at a prime before ensuring all the point-specific moment data and exclusions have been fixed.
