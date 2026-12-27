import PrimitiveMonic
import MakeMarkPole

open AlgebraicFunctionFields.V Polynomial Module
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {a y f δ : F} {n : ℕ} {q P : valuationSubringInProof k F}

theorem ordinary_regular (ha : 0 ≤ P.valuationIdentity a) (hy : 0 ≤ P.valuationIdentity y)
    (hf : f ≠ 0) (hδ : δ ≠ 0) (hd : P.valuationIdentity δ ≤ 0)
    (N : Fin n → Polynomial k) (he : δ*f = ∑ i, aeval a (N i) * y^i.val) :
    0 ≤ P.valuationIdentity f := by
  have h : 0 ≤ P.valuationIdentity (δ*f) := by
    apply (P.vAddIffValuation _).mpr
    rw [he]
    apply P.1.map_sum_le
    intro i _
    rw [map_mul,map_pow]
    refine mul_le_one' ?_ (pow_le_one₀ zero_le ((P.vAddIffValuation _).mp hy))
    simpa only [max_eq_right ((P.vAddIffValuation _).mp ha),one_pow] using
      polynomialValuationBound P a (N i) le_rfl
  rw [P.orderIdentity_2 hδ hf] at h
  omega

theorem pure_two [IsAlgClosed k] [submoduleInProof_4 k F]
    (hg : genusImpl k F = 1) (ht : Transcendental k f)
    (hf : f ∈ pImpl (Finsupp.single q 2)) : PurePole q 2 f := by
  have hreg := (valuationIdentityIff_3 ht.ne_zero).mp hf
  have hq := hreg q
  rw [Finsupp.single_eq_same] at hq
  refine ⟨hf,?_⟩
  rw [q.subtypeIdentity ht.ne_zero]
  suffices -q.valuationIdentity f = 2 by rw [this]
  by_contra hn
  have hu : f ∈ pImpl (Finsupp.single q 1) := by
    rw [valuationIdentityIff_3 ht.ne_zero]
    intro P
    by_cases hp : P = q
    · subst P; rw [Finsupp.single_eq_same]; omega
    · simpa [hp] using hreg P
  have h1 : (1:F) ∈ pImpl (Finsupp.single q 1) := by
    rw [valuationIdentityIff_3 one_ne_zero]
    intro P
    rw [← map_one (algebraMap k F),P.algebraMapEqZero]
    by_cases hp : P = q <;> simp [hp]
  obtain ⟨c,hc⟩ := rrLine hg (Finsupp.degree_single _ _) h1 hu one_ne_zero
  rw [mul_one] at hc
  exact (transcendentalIffRange.mp ht) ⟨c,hc⟩

#print axioms ordinary_regular
#print axioms pure_two
end Buchi.S4.Window.NF.RR
