import Mathlib

namespace Buchi.S2

/-- A squarefree multiplier leaves no room for denominators in an
    integral multiple of a rational square, regardless of its sign. -/
theorem four_class_den (d y : ℤ) (q : ℚ) (hd : Squarefree d)
    (h : (y:ℚ) = d*q^2) : ∃ z : ℤ, y = d*z^2 := by
  have he : y*(q.den:ℤ)^2 = d*q.num^2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hq : (q.num:ℚ) = q*q.den :=
      (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)).mp q.num_div_den
    rw [h,hq]
    ring
  have hc : IsCoprime ((q.den:ℤ)^2) (q.num^2) := q.isCoprime_num_den.symm.pow_left.pow_right
  have hv : (q.den:ℤ)^2 ∣ d := hc.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_left _ _)
  have hu : IsUnit (q.den:ℤ) := hd _ (by rwa [← pow_two])
  obtain ⟨z,hz⟩ : (q.den:ℤ) ∣ q.num := hu.dvd
  refine ⟨z, mul_right_cancel₀ (pow_ne_zero 2 hu.ne_zero) ?_⟩
  rw [he,hz]
  ring

/-- A rational square class of integers has one signed squarefree part. -/
theorem four_class_integral (x : ℤ) :
    ∃ d : ℤ, Squarefree d ∧ ∀ y : ℤ, (∃ q : ℚ, (y:ℚ) = x*q^2) → ∃ z : ℤ, y = d*z^2 := by
  obtain ⟨e,d,he,hd⟩ := exists_sq_mul_squarefree x
  refine ⟨d, hd, ?_⟩
  rintro y ⟨q,hq⟩
  apply four_class_den _ _ (e*q) hd
  rw [hq, ← he]
  push_cast
  ring

#print axioms four_class_integral
end Buchi.S2
