import Mathlib

open IntermediateField
namespace Buchi.S4
noncomputable section

variable {k ι J : Type*} [Field k] [CharZero k]

/-- Field generated jointly by all coordinates of all labelled germs. -/
def germOrbitField (S : ι → J → k) : IntermediateField ℚ k :=
  IntermediateField.adjoin ℚ (⋃ i, Set.range (S i))

theorem germOrbit_mem (S : ι → J → k) (i : ι) (a : J) :
    S i a ∈ germOrbitField S :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.mpr ⟨i,a,rfl⟩)

/-- When each germ is a field embedding, the restricted embeddings
generate exactly the field of their combined images. -/
theorem germOrbit_restrict {K : Type*} [Field K] [Algebra ℚ K]
    (σ : J → K →ₐ[ℚ] k) :
    ∃ τ : J → K →ₐ[ℚ] ↥(germOrbitField (fun j x => σ j x)),
      IntermediateField.adjoin ℚ (⋃ j, Set.range (τ j)) = ⊤ := by
  let E := germOrbitField (fun j x => σ j x)
  let τ : J → K →ₐ[ℚ] E := fun j =>
    (σ j).codRestrict E.toSubalgebra (fun x => germOrbit_mem (fun j x => σ j x) j x)
  have he : Subtype.val '' (⋃ j, Set.range (τ j)) = ⋃ j, Set.range (σ j) := by
    rw [Set.image_iUnion]
    congr 1
    funext j
    rw [← Set.range_comp]
    rfl
  refine ⟨τ,IntermediateField.lift_injective E ?_⟩
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,he]
  rfl

#print axioms germOrbit_restrict
end
end Buchi.S4
