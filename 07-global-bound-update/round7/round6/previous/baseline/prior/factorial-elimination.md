# A single-exponential bound for the two-variable elimination step

This is a paper specialization of the proof of **Arithmetic.V.GrowthSteps.clearElim** in [AAC project 06, revision 91ea0fd9](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P). All the source files cited below were checked against the [MIT SHA-256 manifest](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/logs/src.sha256). The specialization has not been rechecked in Lean.

## Lemma

Let $n\ge1$ be the Witt length and $k_0$ a positive integer. Put

$$
 N=nk_0+1,\qquad
 \kappa=(3n+2)N(3n-3)!(N+1)^{3n-3},\qquad e=\kappa+6n.
$$

For a prime $p>e$ let $P=p^{n-1}$ and take the coefficient field $K=\overline{\mathbb F}_p$. Let $f\ne0$ be a scalar polynomial over $K$ in the slots of two length-$n$ Witt vectors $X,Y$ with weighted degree at most $k_0P$. Slot $j$ has weight $p^j$. Write $D_I f$ for the coefficient of the increment monomial with exponent vector $I$ in $f((X,Y)+_{\rm Witt} Z)$. Then there exist a nonzero ordinary polynomial $B\in K[x,y]$ and finitely many multipliers $A_i$ and indices $I_i$ such that

$$
 B(X_0^P,Y_0^P)=\sum_i A_iD_{I_i} f,\qquad
 \deg B\le e,\quad \deg_{\rm wt} A_i\le eP,\quad
 \operatorname{wt}(I_i)\le6nP .
$$

Neither a degree bound on the number of terms in this sum nor a choice of $B$ uniform in $p$ is required.

## Source verification

1. The normalized weights, scalar ring, and derivative are defined in [DepRestrictSupport.lean, lines 26–78](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/WittCoordinatePolynomials/DepRestrictSupport.lean#L26-L78). The normalized weight of slot $j$ in a vector of depth $n$ is $p^{j+1}/p^n=p^j/P$. The map **isRelPrimeBind** evaluates at a Witt sum, and **D** extracts an increment coefficient. The map **grpOver** sends each ordinary variable to the $P$-th power of the corresponding base slot by [GrpOver.lean, lines 16–18](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/GrpOver.lean#L16-L18).

2. The conclusion with an existential threshold is **PrimeCharPCondition_28** in [ArithmeticCondition.lean, lines 91–95](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcRelativeForms/GrowthFunctionSizes/ArithmeticCondition.lean#L91-L95). Its proof comes from **clearElim** in [ClearElim.lean, lines 100–193](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcRelativeForms/GrowthFunctionSizes/ClearElim.lean#L100-L193). The type **TaylorExpansionCondition** in [MaxFieldWideLeafData.lean, lines 11–22](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcRelativeForms/GrowthFunctionSizes/MaxFieldWideLeafData.lean#L11-L22) lists its hypotheses.

3. For the first hypothesis **PrimeCharPCondition_8**, use **Arithmetic.V.WittTaylorExpansion.aevalIdentity_54** in [AevalIdentity.lean, line 11](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/EffectiveVojtaInequality/WittTaylorExpansion/AevalIdentity.lean#L11), applied to **Arithmetic.V.arithmeticSubmoduleMatrix** in [PrimeCharP.lean, lines 35–38](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/FixedDegreeWittMethod/CharacteristicPElimination/PrimeCharP.lean#L35-L38). The latter has no hypotheses. See [IsPoint.lean, lines 29–32 and 65](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/EffectiveVojtaInequality/WittTaylorExpansion/IsPoint.lean#L29-L65) for the homogenization statement and implication.

4. For the second hypothesis **MvPolynomialCertIsHomogeneousData**, use **Arithmetic.WittCoordinateVanishing.elim**, which has no hypotheses, in [Elim.lean, line 43](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/Elim.lean#L43). The type and **factorialInProof_5** are defined in [FactorialCondition.lean, lines 6–40](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/AbcPolynomialMethod/DerivativeIdealElimination/FactorialCondition.lean#L6-L40).

5. The growth functions in **clearElim** are used solely to majorize the witness. If needed, take $a=n+2$, and **existsLogCard** at indices $0,1$ for the two functions. The condition on these functions follows from **bGtPowLePowRight** in **MaxFieldWideLeafData.lean** with **arithmeticInProof_17** from [EvalIdentityAevalCoeff.lean, line 31](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/06-vojta/src/P/FixedDegreeWittMethod/BlowupSubstitution/EvalIdentityAevalCoeff.lean#L31).

In detail, keep the witness of **ClearElim.lean** lines 102–107, taking $s=2$, $m=n-1$ and its $k=k_0$. It is exactly $e$ in the lemma. The auxiliary bound $e\le G' k_0$ at lines 105–106 can be discarded. Lines 109–143 homogenize $f$ to three Witt vectors of normalized degree $nk_0$, preserving nonvanishing by specialization at the Witt unit. They apply the homogeneous theorem with $r=3$, $m=n-1$, $N=nk_0+1$. It produces a nonzero homogeneous ordinary polynomial of degree at most $\kappa$ and derivative ideal order $2(3m)+1+3=6n-2$. Lines 144–193 dehomogenize the identity. The finite linear span there controls the multipliers as well as the derivatives. In particular the output bounds are $eP$ on multiplier degrees and $6nP$ on derivative orders. This last step matters because ideal membership alone gives no multiplier bound. The specialization is a use of the explicit witness in a particular proof, so the coarse growth-function bound causes no loss.

The parameter values and integer calculations for this application are in **main.md** and **scales.py**.
