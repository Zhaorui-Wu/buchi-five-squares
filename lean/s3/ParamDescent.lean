import ParamBinary

open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S3.Param

/-- Separation on a Galois orbit descends the recovered coordinate to
the residue field of the projected point. -/
theorem separated_mem (z y : AlgebraicNumbers)
    (h : ∀ σ : AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers, σ z = z → σ y = y) :
    y ∈ IntermediateField.adjoin ℚ ({z} : Set AlgebraicNumbers) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {z}),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (hσ z (IntermediateField.mem_adjoin_simple_self ℚ z))

#print axioms separated_mem
end Buchi.S3.Param
