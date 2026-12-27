import Mathlib

/-! Cramer vectors attached to the rows inserted to complete a square system. -/
namespace Buchi.S3.Param
open Matrix Submodule

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem parameterKernel_adjugate_le (D : Matrix κ κ ℤ) (R : ℝ) (hR : 1 ≤ R)
    (hD : ∀ i j, |(D i j:ℝ)| ≤ R) (i j : κ) :
    |(D.adjugate i j:ℝ)| ≤ ((Fintype.card κ:ℝ)*R)^Fintype.card κ := by
  let T := D.updateRow j (Pi.single i 1)
  let S := (Int.castRingHom ℝ).mapMatrix T
  have hs : ∀ r s, |S r s| ≤ R := by
    intro r s
    change |(T r s:ℝ)| ≤ R
    rw [show T = D.updateRow j (Pi.single i 1) by rfl, updateRow_apply]
    split
    · by_cases h : s = i
      · simpa [h] using hR
      · simpa [Pi.single_eq_of_ne h] using zero_le_one.trans hR
    · exact hD r s
  rw [adjugate_apply]
  change |(Int.castRingHom ℝ) T.det| ≤ _
  rw [RingHom.map_det, mul_pow]
  refine (Matrix.det_le (abv := AbsoluteValue.abs) (A := S) (x := R) hs).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (Fintype.card κ))
    (pow_nonneg (zero_le_one.trans hR) _)

/-- The columns at the added rows form a basis of the kernel of the other rows. -/
theorem parameterKernel_adjugate (S : Matrix κ κ ℚ) (I : Set κ) (hS : IsUnit S)
    (V : Submodule ℚ (κ → ℚ))
    (hV : ∀ x, x ∈ V ↔ ∀ i ∈ I, (S *ᵥ x) i = 0) :
    let g := fun j : {j // j ∉ I} => S.adjugate.col j.val
    LinearIndependent ℚ g ∧ span ℚ (Set.range g) = V := by
  classical
  intro g
  have hd : S.det ≠ 0 := (S.isUnit_iff_isUnit_det.mp hS).ne_zero
  have hi : LinearIndependent ℚ S.adjugate.col := by
    rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, det_adjugate]
    exact (isUnit_iff_ne_zero.mpr hd).pow _
  refine ⟨hi.comp _ Subtype.val_injective, le_antisymm (span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j,rfl⟩
    apply (hV (g j)).mpr
    intro i h
    have hij : i ≠ j.val := fun e => j.property (e ▸ h)
    change (S * S.adjugate) i j.val = 0
    rw [mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  · intro x hx
    let y := S *ᵥ x
    have hxy : ∑ i, y i • S.adjugate.col i = S.det • x := by
      have he : ∑ i, y i • S.adjugate.col i = S.adjugate *ᵥ y := by
        funext j
        simp [mulVec, dotProduct, mul_comm]
      rw [he, show y = S *ᵥ x from rfl, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hyx : S.det • x ∈ span ℚ (Set.range g) := by
      rw [← hxy]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h : i ∈ I
      · have hy : y i = 0 := (hV x).mp hx i h
        rw [hy, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (subset_span ⟨⟨i,h⟩,rfl⟩)
    simpa [inv_smul_smul₀ hd] using Submodule.smul_mem _ (S.det)⁻¹ hyx

#print axioms parameterKernel_adjugate

end Buchi.S3.Param
