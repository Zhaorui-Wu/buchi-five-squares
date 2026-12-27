import Mathlib

namespace Buchi.S11
noncomputable section

/-- All three powers are real powers, so evaluation never constructs an
integer of tower height. -/
def tower216 : ℝ := (2:ℝ) ^ ((2:ℝ) ^ ((2:ℝ) ^ (216:ℝ)))

private theorem log_tower (x H : ℝ) (hH : (2:ℝ) ^ ((2:ℝ)^x) ≤ H) :
    (2:ℝ) ^ (x - 1) < Real.log H := by
  have h2 : (0:ℝ) < 2 := by norm_num
  apply lt_of_lt_of_le _ (Real.log_le_log (Real.rpow_pos_of_pos h2 _) hH)
  rw [Real.log_rpow h2, Real.rpow_sub h2, Real.rpow_one, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (by linarith [Real.log_two_gt_d9]) (Real.rpow_pos_of_pos h2 _)

theorem height_ceiling {H h : ℝ} (hh : h = Real.log H) (hH : tower216 ≤ H) :
    (2:ℝ) ^ ((2:ℝ) ^ (216:ℝ) - 1) < h := by
  rw [hh]
  exact log_tower _ H hH

/-- A dyadic bound for any integer threshold suffices; the exponent B is
kept symbolic throughout the conversion to real powers. -/
theorem threshold (B F : ℕ) (b : B + 1 ≤ 2^216) (hf : F ≤ 2^B)
    {H h : ℝ} (hh : h = Real.log H) (hH : tower216 ≤ H) : (F:ℝ) < h := by
  have hb : (B:ℝ) + 1 ≤ (2:ℝ) ^ (216:ℕ) := by exact_mod_cast b
  have he : (B:ℝ) ≤ (2:ℝ) ^ (216:ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hb
  calc
    (F:ℝ) ≤ (2:ℝ) ^ B := by exact_mod_cast hf
    _ = (2:ℝ) ^ (B:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2:ℝ) ^ ((2:ℝ) ^ (216:ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ < h := height_ceiling hh hH

end
end Buchi.S11
