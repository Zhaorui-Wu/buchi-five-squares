import GermBasisQuadratic
import GermPowerBasis
import SpecializeDenominator

/-! From normalized logarithmic heights of generators to a small
integral vector-space basis, without a common denominator. -/
open NumberField Module IntermediateField Buchi.S4.Window
open MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem SmallIntegralBasis.of_heights {S : Set K} (hs : IntermediateField.adjoin ℚ S = ⊤)
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ x ∈ S, absoluteLogHeight x ≤ H) :
    SmallIntegralBasis K (((finrank ℚ K - 1:ℕ):ℝ) * (2 * (finrank ℚ K * H))) := by
  choose n hn hd hi using fun x : S => NumberField.exists_nat_le_mulHeight₁ x.val
  let T := Set.range fun x : S => (n x:K) * x.val
  have ht : IntermediateField.adjoin ℚ T = ⊤ := by
    let E := IntermediateField.adjoin ℚ T
    apply top_unique
    rw [← hs]
    refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
    let i : S := ⟨x,hx⟩
    have hm : (n i:K) * x ∈ E := subset_adjoin _ _ ⟨i,rfl⟩
    change x ∈ E
    simpa only [mul_div_cancel_left₀ x (Nat.cast_ne_zero.mpr (hn i))] using
      E.div_mem hm (E.natCast_mem (n i))
  refine small_basis_of_generators ht (by positivity) ?_ ?_
  · rintro ψ _ ⟨i,rfl⟩
    have hh' : Height.logHeight₁ i.val ≤ (finrank ℚ K:ℝ) * H := by
      rw [mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp (hh _ i.prop)
    have hn' := hd i
    rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast,two_mul,Real.exp_add]
    apply mul_le_mul _ ((Window.NF.archHeight i.val ψ).trans (Real.exp_le_exp.mpr hh'))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Height.logHeight₁_eq_log_mulHeight₁] at hh'
    exact hn'.trans ((Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).mp hh')
  · rintro _ ⟨i,rfl⟩
    exact hi i

#print axioms SmallIntegralBasis.of_heights
end
end Buchi.S4
