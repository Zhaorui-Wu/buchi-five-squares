import FourSignProjection
import Mathlib.FieldTheory.Galois.Basic

namespace Buchi.S2

/-- A boundary orbit of degree at most two has an involution whose
    fixed elements are rational. In degree one the identity suffices. -/
theorem small_involution (L : Type) [Field L] [CharZero L] [FiniteDimensional ℚ L]
    (h : Module.finrank ℚ L ≤ 2) :
    ∃ τ : L →+* L, Function.Involutive τ ∧
      ∀ z : L, τ z = z → ∃ q : ℚ, (q : L) = z := by
  have hp : 0 < Module.finrank ℚ L := Module.finrank_pos
  rcases (by omega : Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 2) with h₁ | h₂
  · refine ⟨RingHom.id L, fun _ => rfl, fun z _ => ?_⟩
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h₁).2 z
  · let _ : Algebra.IsQuadraticExtension ℚ L := { finrank_eq_two' := h₂ }
    have hc : Nat.card (L ≃ₐ[ℚ] L) = 2 := (IsGalois.card_aut_eq_finrank ℚ L).trans h₂
    obtain ⟨σ,hσ,unique⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[ℚ] L)).mp hc
    have hs : σ * σ = 1 := by
      by_contra hne
      exact hσ (mul_left_cancel ((unique _ hne).trans (mul_one σ).symm))
    refine ⟨σ.toRingEquiv.toRingHom, ?_, ?_⟩
    · intro z
      change (σ * σ) z = z
      rw [hs]
      rfl
    · intro z hz
      suffices z ∈ Set.range (algebraMap ℚ L) from this
      apply (IsGalois.mem_range_algebraMap_iff_fixed z).mpr
      intro f
      by_cases hf : f = 1
      · rw [hf]
        rfl
      · rw [unique f hf]
        exact hz

#print axioms small_involution
end Buchi.S2
