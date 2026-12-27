import Mathlib

namespace Buchi.S2

variable {L : Type} [Field L] [CharZero L]

/-- Factor the cubic on the line through two points with distinct
    abscissas. Its value at each root gives one square test for the trace. -/
theorem trace_chord_factor (x z m b : L) (hne : x ≠ z)
    (hx : (m*x+b)^2 = x*(x+1)*(x+4)) (hz : (m*z+b)^2 = z*(z+1)*(z+4)) :
    ∀ u : L, u*(u+1)*(u+4) - (m*u+b)^2 = (u-x)*(u-z)*(u-(m^2-5-x-z)) := by
  have hv : x^2+x*z+z^2+(5-m^2)*(x+z)+4-2*m*b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hz - hx
  intro u
  linear_combination (u-x)*hv - hx

/-- The factors x, x+1, x+4 on a projected quartet are a rational
    constant times a square. Their conjugate products are rational squares. -/
theorem trace_norm_square (τ : L →+* L) (hτ : Function.Involutive τ)
    (fix : ∀ z : L, τ z = z → ∃ q : ℚ, (q:L) = z)
    (x : L) (k : ℚ) (a : L) (hx : x = k*a^2) :
    ∃ q : ℚ, x*τ x = (q:L)^2 := by
  obtain ⟨v,hv⟩ := fix (a*τ a) (by rw [map_mul,hτ a,mul_comm])
  refine ⟨k*v, ?_⟩
  rw [Rat.cast_mul,hv,hx,map_mul,map_ratCast,map_pow]
  ring

/-- Extract the third root as a rational square. -/
theorem trace_root_square (x z : L) (r s q : ℚ) (hx : x ≠ 0) (hz : z ≠ 0)
    (hq : x*z = (q:L)^2) (he : x*z*r = (s:L)^2) : IsSquare r := by
  have hn : q ≠ 0 := by
    intro h
    exact mul_ne_zero hx hz (by simp [hq,h])
  refine ⟨s/q, Rat.cast_injective (α := L) ?_⟩
  have hn' : (q:L) ≠ 0 := by exact_mod_cast hn
  push_cast
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hn'),← hq,mul_comm,he]

/-- A zero third abscissa forces the other two abscissas to have product 4. -/
theorem trace_product_four (x z m b : L)
    (h : ∀ u : L, u*(u+1)*(u+4)-(m*u+b)^2 = (u-x)*(u-z)*(u-0)) :
    x*z = 4 := by
  have hb : b = 0 := by simpa using h 0
  subst b
  linear_combination (h (-1) - h 1) / 2

#print axioms trace_product_four
end Buchi.S2
