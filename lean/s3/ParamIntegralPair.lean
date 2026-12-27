import Mathlib

/-! Simultaneous clearing of denominators for a rational parametrization. -/

namespace Buchi.S3.Param

open Polynomial IsLocalization
open scoped nonZeroDivisors

variable {D : Type*} [Field D]

private theorem clear_at [CharZero D] (r : D) (p : ℚ[X]) :
    ∃ (b : ℤ) (P : ℤ[X]), (b : D) ≠ 0 ∧ aeval r P = (b : D) * aeval r p := by
  obtain ⟨b, hb, he⟩ := integerNormalization_spec ℤ⁰ p
  refine ⟨b, integerNormalization ℤ⁰ p, ?_, ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero hb
  · rw [← aeval_map_algebraMap ℚ, he, map_zsmul, zsmul_eq_mul]

/-- Use the product of the two clearing factors so that the ratio is unchanged. -/
theorem integral_pair {k : Type*} [Field k] [CharZero k] [Algebra k D]
    {r a : D} {p q : ℚ[X]} (hr : Transcendental k r) (hq : q ≠ 0)
    (ha : a * aeval r (q.map (algebraMap ℚ k)) = aeval r (p.map (algebraMap ℚ k))) :
    ∃ f g : ℤ[X], aeval r g ≠ 0 ∧ a * aeval r g = aeval r f := by
  let _ : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
  have hq' : aeval r (q.map (algebraMap ℚ k)) ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hr)).mpr
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ k).injective).mpr hq)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at ha
  rw [aeval_map_algebraMap] at hq'
  obtain ⟨b, P, hb, hp⟩ := clear_at r p
  obtain ⟨c, Q, hc, hQ⟩ := clear_at r q
  refine ⟨c • P, b • Q, ?_, ?_⟩
  · rw [map_zsmul, zsmul_eq_mul, hQ]
    exact mul_ne_zero hb (mul_ne_zero hc hq')
  · rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hQ, hp, ← ha]
    ring

#print axioms integral_pair

end Buchi.S3.Param
