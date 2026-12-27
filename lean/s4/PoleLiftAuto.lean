import Mathlib

namespace Buchi.S4

/-- Conjugate an E-automorphism into the image of the embedding and
extend it to the normal ambient field. In particular, this applies to
AA = AlgebraicNumbers and any number field K over E. -/
theorem poleLiftAuto {AA K : Type*} [Field AA] [CharZero AA] [Normal ℚ AA]
    {E : IntermediateField ℚ AA} [Field K] [Algebra E K]
    (φ : K →ₐ[E] AA) (σ : K ≃ₐ[E] K) :
    ∃ τ : AA ≃ₐ[ℚ] AA, τ ∈ E.fixingSubgroup ∧ ∀ z : K, τ (φ z) = φ (σ z) := by
  let e := φ.equivFieldRange
  let g : φ.fieldRange ≃ₐ[E] φ.fieldRange := e.symm.trans (σ.trans e)
  let τ := g.liftNormal AA
  refine ⟨τ.restrictScalars ℚ,?_,fun z => ?_⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact τ.commutes (⟨x,hx⟩ : E)
  · have h := g.liftNormal_commutes AA (e z)
    rw [show g (e z) = e (σ z) by simp [g]] at h
    exact h

#print axioms poleLiftAuto
end Buchi.S4
