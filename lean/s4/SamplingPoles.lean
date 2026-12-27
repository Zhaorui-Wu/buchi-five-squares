import PoleBudget
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
/-- A polynomial of total degree ≤ d in elements of L(A) belongs to
L(dA). This uses total, not separate, degrees. -/
theorem evalPole {σ : Type} {A : Dv k F} (ha : 0 ≤ A) {v : σ → F}
    (hv : ∀ i, v i ∈ pImpl A) {d : ℕ} {p : MvPolynomial σ k}
    (hp : p.totalDegree ≤ d) : aeval v p ∈ pImpl (d • A) := by
  classical
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro s hs
  have hprod (t : Finset σ) : (∏ i ∈ t, v i ^ s i) ∈ pImpl ((∑ i ∈ t, s i) • A) := by
    induction t using Finset.induction_on with
    | empty => exact withZeroIff.mpr (by simp)
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, add_smul]
      exact mulMemAdd_2 (powMembership_31 (hv i) (s i)) ih
  have hle := (le_totalDegree hs).trans hp
  rw [aeval_monomial, ← Algebra.smul_def]
  apply Submodule.smul_mem
  exact withZeroExpLeExpLe (nsmul_le_nsmul_left ha hle) (hprod s.support)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem sampleRegular {σ : Type} {A : Dv k F} {v : σ → F}
    (hv : ∀ i, v i ∈ pImpl A) (P : valuationSubringInProof k F) (hP : A P = 0) :
    ∀ i, P.1 (v i) ≤ 1 := by
  intro i
  simpa [hP] using (withZeroIff.mp (hv i) P)

/-- Vanishing at a finite set of places improves the pole divisor
coefficient by one at each of them. -/
theorem imposeSamples {A : Dv k F} (T : Finset (valuationSubringInProof k F))
    {z : F} (hz : z ∈ pImpl A) (hoff : ∀ P ∈ T, A P = 0)
    (hzero : ∀ P ∈ T, P.ev z = 0) :
    z ∈ pImpl (A - ∑ P ∈ T, mvPolynomialEqAeval P) := by
  classical
  by_cases h : z = 0
  · simp [h]
  rw [valuationIdentityIff_3 h]
  intro Q
  have hb := (valuationIdentityIff_3 h).mp hz Q
  have he : (∑ P ∈ T, mvPolynomialEqAeval P) Q = if Q ∈ T then 1 else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finsupp.sub_apply, he]
  split_ifs with hQ
  · have hreg : Q.1 z ≤ 1 := by simpa [hoff Q hQ] using withZeroIff.mp hz Q
    have := (Q.valuationIdentityPos h).mpr ((Q.valuationIff_7 hreg).mp (hzero Q hQ))
    rw [hoff Q hQ]
    omega
  · simpa using hb

/-- Actual sample evaluation and function-field evaluation have the
same kernel below the indicated degree threshold. -/
theorem sampleZeros {σ : Type} {A : Dv k F} (ha : 0 ≤ A) {v : σ → F}
    (hv : ∀ i, v i ∈ pImpl A) {d : ℕ} {p : MvPolynomial σ k} (hp : p.totalDegree ≤ d)
    (T : Finset (valuationSubringInProof k F)) (hoff : ∀ P ∈ T, A P = 0)
    (hmany : (d : ℤ) * A.degree < T.card) :
    (∀ P ∈ T, eval (fun i => P.ev (v i)) p = 0) ↔ aeval v p = 0 := by
  constructor
  · intro h
    have hz : ∀ P ∈ T, P.ev (aeval v p) = 0 := fun P hP =>
      (P.mvPolynomialIdentity_35 v (sampleRegular hv P (hoff P hP)) p).2.trans (h P hP)
    have hm := imposeSamples T (evalPole ha hv hp)
      (by intro P hP; simp [hoff P hP]) hz
    apply sampleInjectivity _ _ _ _ hm
    rw [map_sum]
    simpa only [Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one] using hmany
  · intro h P hP
    rw [← (P.mvPolynomialIdentity_35 v (sampleRegular hv P (hoff P hP)) p).2, h]
    exact P.optionEquivLeftEqAeval (by simp)

#print axioms sampleZeros
end Buchi.S4
