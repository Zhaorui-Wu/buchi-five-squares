import FourChord
import FourTraceScreen

namespace Buchi.S2
open FourKind
variable {L : Type} [Field L] [CharZero L]

/-- The line through two distinct conjugate points is rational, as is
    the third abscissa on the consecutive cubic. -/
theorem rational_secant (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (x y : L) (hne : x ≠ τ x) :
    ∃ m b r : ℚ, (m:L)*x+b = y ∧ (m:L)*τ x+b = τ y ∧
      (r:L) = (m:L)^2 - 5 - x - τ x := by
  let M := (y-τ y)/(x-τ x)
  have hM : τ M = M := by
    unfold M
    rw [map_div₀,map_sub,map_sub,hτ x,hτ y,← neg_sub y,← neg_sub x,neg_div_neg_eq]
  have hB : τ (y-M*x) = y-M*x := by
    rw [map_sub,map_mul,hM]
    have hm : M*(x-τ x) = y-τ y := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    linear_combination hm
  obtain ⟨m,hm⟩ := fix M hM
  obtain ⟨b,hb⟩ := fix _ hB
  obtain ⟨r,hr⟩ := fix (M^2-5-x-τ x) (by
    rw [map_sub,map_sub,map_sub,map_pow,hM,hτ x,map_ofNat]
    ring)
  have he : (m:L)*x+b = y := by rw [hm,hb]; ring
  refine ⟨m,b,r,he,?_,by rw [hm,hr]⟩
  simpa only [map_add,map_mul,map_ratCast] using congrArg τ he

/-- A direct arithmetic interface for the trace of a conjugate pair on
    the cubic. For distinct abscissas the third intersection of the
    secant, after reflection, is the trace point. -/
def SecantRelation (τ : L →+* L) (x y : L) : Prop :=
  ∀ m b r : ℚ, (m:L)*x+b = y → (m:L)*τ x+b = τ y →
    (r:L) = (m:L)^2-5-x-τ x →
    ∀ h : consecutive.curve.Equation r (-(m*r+b)),
      ∃ d n : ℤ, 0 < d ∧ d • WeierstrassCurve.Affine.Point.mk h = n • consecutive.signPoint

theorem secant_conjugate (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (x y a u v : L) (hne : x ≠ τ x)
    (hc : y^2 = x*(x+1)*(x+4))
    (ha : x = 2*a^2) (hu : x+1 = 3*u^2) (hv : x+4 = 6*v^2)
    (hs : SecantRelation τ x y) : x * τ x = 4 := by
  obtain ⟨m,b,r,hx,hz,hr⟩ := rational_secant τ hτ fix x y hne
  have hc' : (τ y)^2 = τ x*(τ x+1)*(τ x+4) := by simpa [map_ofNat] using congrArg τ hc
  have h := trace_chord_factor x (τ x) m b hne (hx ▸ hc) (hz ▸ hc')
  rw [← hr] at h
  have hR : consecutive.curve.Equation r (-(m*r+b)) := by
    rw [curve_eq,neg_sq]
    change (m*r+b)^2 = r*(r+1)*(r+4)
    apply Rat.cast_injective (α := L)
    push_cast
    exact (sub_eq_zero.mp (by simpa using h r :
      (r:L)*(r+1)*(r+4) - (m*r+b)^2 = 0)).symm
  obtain ⟨d,n,hd,he⟩ := hs m b r hx hz hr hR
  have square (s k : ℚ) (z : L) (hk : x+s = k*z^2)
      (hq : (s:L) = 0 ∨ (s:L) = 1 ∨ (s:L) = 4) : IsSquare (r+s) := by
    have hn : x+s ≠ 0 := by
      intro hh
      apply hne
      rw [eq_neg_of_add_eq_zero_left hh, map_neg, map_ratCast]
    obtain ⟨q,hq'⟩ := trace_norm_square τ hτ fix _ k z hk
    apply trace_root_square (x+s) (τ (x+s)) (r+s) (b-m*s) q hn ((map_ne_zero τ).mpr hn) hq'
    rw [map_add,map_ratCast,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]
    have ht := h (-(s:L))
    have hzero : -(s:L)*(-(s:L)+1)*(-(s:L)+4) = 0 := by
      rcases hq with e|e|e <;> rw [e] <;> ring
    rw [hzero] at ht
    linear_combination ht
  have h₀ : IsSquare r := by
    simpa using square 0 2 a (by simpa) (by simp)
  have h₁ := square 1 3 u (by simpa) (by simp)
  have h₄ := square 4 6 v (by simpa) (by simp)
  have hr0 := trace_abscissa_zero _ r rfl d n hd he h₀ h₁ h₄
  rw [hr0,Rat.cast_zero] at h
  exact trace_product_four _ _ _ _ h

#print axioms secant_conjugate

end Buchi.S2
