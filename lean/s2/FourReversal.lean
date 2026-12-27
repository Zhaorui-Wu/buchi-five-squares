import FourSecant
import FourGroupBoundary

namespace Buchi.S2

variable {L : Type} [Field L] [CharZero L]

private theorem parameter_reverse (τ : L →+* L) (T x : L)
    (he : x*(T+3) = 2*T) (h : x = τ x ∨ x*τ x = 4) :
    τ T = T ∨ τ T = -3-T := by
  have he' : τ x*(τ T+3) = 2*τ T := by simpa [map_ofNat] using congrArg τ he
  rcases h with h|h
  · left
    rw [← h] at he'
    have hn : x-2 ≠ 0 := by
      intro hz
      rw [sub_eq_zero.mp hz] at he
      have hf : (6:L) = 0 := by linear_combination he
      exact (by norm_num : (6:L) ≠ 0) hf
    apply mul_left_cancel₀ hn
    linear_combination he' - he
  · right
    have ht : (2*T)*(2*τ T) = 4*((T+3)*(τ T+3)) := by
      rw [← he, ← he', ← h]
      ring
    linear_combination -ht / 12

theorem four_reverse (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (a u v b B : L) (hB : B ≠ 0)
    (hu : u^2 = a^2+B) (hv : v^2 = a^2+2*B) (hb : b^2 = a^2+3*B)
    (hs : ∀ x y, x = 2*(a/b)^2 → y = 6*a*u*v/b^3 → x ≠ τ x →
      y^2 = x*(x+1)*(x+4) → SecantRelation τ x y) :
    τ (a^2/B) = a^2/B ∨ τ (a^2/B) = -3-a^2/B := by
  by_cases hn : b = 0
  · have h : a^2/B = -3 := (div_eq_iff hB).mpr (by rw [hn] at hb; linear_combination -hb)
    left
    rw [h,map_neg,map_ofNat]
  let x := 2*(a/b)^2
  apply parameter_reverse τ _ x
  · unfold x
    field_simp
    rw [hb]
    ring
  by_cases h : x = τ x
  · exact .inl h
  right
  have hc : (6*a*u*v/b^3)^2 = x*(x+1)*(x+4) := by
    simpa [FourKind.k,FourKind.ell,FourKind.c,FourKind.e,x] using
      FourKind.consecutive.cubic a u v b B hu (by simpa [FourKind.j])
        (by simpa [FourKind.last]) hn
  apply secant_conjugate τ hτ fix _ _ (a/b) (u/b) (v/b) h hc rfl _ _ (hs _ _ rfl rfl h hc)
  · unfold x
    field_simp
    rw [hb,hu]
    ring
  · unfold x
    field_simp
    rw [hb,hv]
    ring

#print axioms four_reverse
end Buchi.S2
