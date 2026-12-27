import LowHom

open MvPolynomial
namespace Buchi.S9
noncomputable section

/-- If the affine equation is independent of W, so is its homogeneous lift.
    Projection onto z,x,Z,y commutes with the z = 1 chart. -/
theorem first_supported {k : Type} [Field k] (p : ℕ) (F : Polynomial (Slots k 21))
    (H : BoxSlots k 21) (d : ℕ) (h : IsWeightedHomogeneous (hWeight p) H d)
    (he : flattenPair k 21 H = C F) : H ∈ supported k (retained 21) := by
  let ι : retained 21 → Option (Increments 21) := Subtype.val
  have hi : Function.Injective ι := Subtype.val_injective
  let π : BoxSlots k 21 →ₐ[k] BoxSlots k 21 := (rename ι).comp (killCompl hi)
  have hx (i : Option (Increments 21)) (hi' : i ∈ retained 21) : π (X i) = X i := by
    let j : retained 21 := ⟨i,hi'⟩
    have hu : rename ι (X j : MvPolynomial (retained 21) k) = X i := rename_X ι j
    rw [← hu, show π = _ from rfl, AlgHom.comp_apply, killCompl_rename_app]
  have hz (i : Fin 21) : π (X (some (true,i.succ))) = 0 := by
    have hn : some (true,i.succ) ∉ Set.range ι := by
      rintro ⟨j,hj⟩
      have := j.property true i.succ hj
      simp at this
    simp [π, killCompl, hn]
  let ψ : PairSlots k 21 →+* PairSlots k 21 := C.comp constantCoeff
  have hp : (flattenPair k 21).comp π.toRingHom = ψ.comp (flattenPair k 21) := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro z
      simp [flattenPair,pairC,ψ,algHom_C]
    · rintro (_|⟨b,j⟩)
      · simp [hx none (by simp [retained]),flattenPair,ψ]
      cases b with
      | false =>
        have hj : some (false,j) ∈ retained 21 := by simp [retained]
        simp [hx _ hj,flattenPair,originSlot,ψ]
      | true =>
        cases j using Fin.cases with
        | zero =>
          have hj : some (true,0) ∈ retained 21 := by simp [retained]
          simp [hx _ hj,flattenPair,originSlot,coords,ψ]
        | succ j => simp [hz,flattenPair,originSlot,coords,j.isLt,ψ]
  have hpH : IsWeightedHomogeneous (hWeight p) (π H) d := by
    intro e hne
    exact h (mem_support_iff.mp (support_rename_killCompl_subset hi (mem_support_iff.mpr hne)))
  have hs : flattenPair k 21 (π H) = flattenPair k 21 H := by
    change ((flattenPair k 21).comp π.toRingHom) H = _
    rw [hp, RingHom.comp_apply, he]
    simp [ψ]
  rw [supported_eq_range_rename]
  exact ⟨killCompl hi H, Iterated.flatten_injective hpH h hs⟩

#print axioms first_supported
end
end Buchi.S9
