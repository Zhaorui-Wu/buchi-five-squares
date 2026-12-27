import FrameExtend

open IntermediateField Module Buchi.S4.Window Buchi.S4.Window.NF
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {E : IntermediateField ℚ AA} [NumberField E] {l : ℝ}

/-- Restrict to the precise coefficient field, keeping the original
generators and their absolute heights, including for an empty set. -/
theorem seed_field_exact (hd : finrank ℚ E ≤ B) (s : Set E)
    (hs : ∀ z ∈ s, absoluteLogHeight z ≤ (B:ℝ)^75*l) :
    ∃ (K : IntermediateField ℚ AA) (_ : NumberField K) (g : Set K),
      K = IntermediateField.adjoin ℚ (Subtype.val '' s) ∧ K ≤ E ∧ finrank ℚ K ≤ B ∧
      IntermediateField.adjoin ℚ g = ⊤ ∧
      (∀ z ∈ g, absoluteLogHeight z ≤ (B:ℝ)^75*l) ∧ (∀ z ∈ s, (z:AA) ∈ K) := by
  let K := IntermediateField.adjoin ℚ (Subtype.val '' s)
  have hK : K ≤ E := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hf : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hK).toLinearMap
      (IntermediateField.inclusion hK).injective
  let _ : NumberField K := {}
  let g : Set K := IntermediateField.inclusion hK ⁻¹' s
  have hmem (z : E) (hz : z ∈ s) : (z:AA) ∈ K := subset_adjoin ℚ _ ⟨z,hz,rfl⟩
  have him : Subtype.val '' g = Subtype.val '' s := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨IntermediateField.inclusion hK z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨_,hmem z hz⟩,hz,rfl⟩
  refine ⟨K,inferInstance,g,rfl,hK,(finrank_le_of_le_right hK).trans hd,?_,?_,hmem⟩
  · apply IntermediateField.lift_injective K
    rw [lift_adjoin,lift_top,him]
  · intro z hz
    rw [← height_inclusion hK]
    exact hs _ hz

theorem seed_field (hd : finrank ℚ E ≤ B) (s : Set E)
    (hs : ∀ z ∈ s, absoluteLogHeight z ≤ (B:ℝ)^75*l) :
    ∃ (K : IntermediateField ℚ AA) (_ : NumberField K) (g : Set K),
      K ≤ E ∧ finrank ℚ K ≤ B ∧ IntermediateField.adjoin ℚ g = ⊤ ∧
      (∀ z ∈ g, absoluteLogHeight z ≤ (B:ℝ)^75*l) ∧ (∀ z ∈ s, (z:AA) ∈ K) := by
  obtain ⟨K,hK,g,_,h⟩ := seed_field_exact hd s hs
  exact ⟨K,hK,g,h⟩

#print axioms seed_field
end
end Buchi.S4
