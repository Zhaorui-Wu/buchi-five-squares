import Mathlib
namespace Buchi.S4

variable {k : Type} [Field k] [CharZero k]

theorem finite_pair (q : ℚ) (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) :
    max (v (q.den : k)) (v (q.num : k)) = 1 := by
  have H (n : ℤ) : v (n:k) ≤ 1 := hv.apply_intCast_le_one (map_zero_le v 1)
    (map_one v) (map_neg_eq_map v)
  have hD : v (q.den:k) ≤ 1 := by simpa using H q.den
  obtain ⟨a,b,hab⟩ := Rat.isCoprime_num_den q
  have ht : (a:k) * q.num + (b:k) * q.den = 1 := by exact_mod_cast hab
  apply le_antisymm (max_le hD (H q.num))
  have hh := hv ((a:k) * q.num) ((b:k) * q.den)
  rw [ht,map_one,map_mul,map_mul,max_comm] at hh
  exact hh.trans (max_le_max (mul_le_of_le_one_left (v.nonneg _) (H b))
    (mul_le_of_le_one_left (v.nonneg _) (H a)))

theorem ratio_local (q : ℚ) (v : AbsoluteValue k ℝ) :
    Real.log (max 1 (v (algebraMap ℚ k q))) + Real.log (v (q.den:k)) =
      Real.log (max (v (q.den:k)) (v (q.num:k))) := by
  have hd : v (q.den:k) ≠ 0 := mt v.eq_zero.mp (by exact_mod_cast q.den_nz)
  have he : algebraMap ℚ k q * (q.den:k) = (q.num:k) := by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ k) (Rat.mul_den_eq_num q)
  rw [← Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hd,
    max_mul_of_nonneg _ _ (v.nonneg _),one_mul,← map_mul,he]

/-- The rational contribution is exact. The product formula is needed
    only for the (nonzero) integer denominator of q. -/
theorem rational_place_sum (q : ℚ) {ι : Type} (places : Finset ι)
    (v : ι → AbsoluteValue k ℝ) (weight : ι → ℝ) (arch : ι → Bool)
    (ha : ∀ i ∈ places, arch i = true → ∀ z : ℤ, v i (z:k) = z.natAbs)
    (hu : ∀ i ∈ places, arch i = false → IsNonarchimedean (v i))
    (hw : ∑ i ∈ places, weight i * (if arch i then (1:ℝ) else 0) = 1)
    (hd : ∑ i ∈ places, weight i * Real.log (v i (q.den:k)) = 0) :
    Height.logHeight₁ q = ∑ i ∈ places, weight i * Real.log (max 1 (v i (algebraMap ℚ k q))) := by
  calc
    _ = ∑ i ∈ places, weight i * (if arch i then (1:ℝ) else 0) * Height.logHeight₁ q := by
      rw [← Finset.sum_mul, hw, one_mul]
    _ = ∑ i ∈ places, weight i * Real.log (max 1 (v i (algebraMap ℚ k q))) +
        ∑ i ∈ places, weight i * Real.log (v i (q.den:k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← mul_add,ratio_local,mul_assoc]
      congr 1
      cases h : arch i with
      | false => simp [finite_pair q (v i) (hu i hi h)]
      | true =>
        have he : v i (q.den:k) = q.den := by simpa using ha i hi h q.den
        simp only [if_true, one_mul, he, ha i hi h q.num, Rat.logHeight₁_eq_log_max,
          Nat.cast_max, max_comm]
    _ = _ := by rw [hd, add_zero]

#print axioms rational_place_sum
end Buchi.S4
