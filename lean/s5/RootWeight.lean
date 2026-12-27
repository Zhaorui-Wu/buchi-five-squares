import RootWindow
import VanishingRules

open Buchi.S11.Source06

namespace Buchi.S5.RootBounds

variable {Y : Roots} {H : ℕ} (hY : RootBounds Y H)

include hY

theorem one_le_log : 1 ≤ Real.log H := by
  have h : (3 : ℝ) ≤ H := by exact_mod_cast (show 3 ≤ H by have := hY.large; omega)
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (H : ℝ))).mpr
    (Real.exp_one_lt_three.le.trans h)

theorem log_pos : 0 < Real.log H := lt_of_lt_of_le zero_lt_one hY.one_le_log

/-- The first root is nonzero, so the log-plus cutoff is redundant. -/
theorem T_log : intLogHeight (T Y) = 2 * Real.log (Y 0) := by
  have h : (1 : ℝ) ≤ Y 0 := by exact_mod_cast (show 1 ≤ Y 0 from hY.first_pos)
  have hs : (1 : ℝ) ≤ (Y 0 : ℝ)^2 := one_le_pow₀ h
  rw [intLogHeight, T, Int.cast_pow, Int.cast_natCast,
    abs_of_nonneg (sq_nonneg _), max_eq_right hs, Real.log_pow]
  norm_num

theorem T_weight :
    intLogHeight (T Y) / Real.log H = 2 * (Real.log (Y 0) / Real.log H) := by
  rw [hY.T_log, mul_div_assoc]

theorem T_height : intLogHeight (T Y) ≤ 2 * Real.log H := by
  have hp : (0 : ℝ) < Y 0 := by exact_mod_cast hY.first_pos
  rw [hY.T_log]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hp (by exact_mod_cast hY.upper 0)) (by norm_num)

theorem S_height : intLogHeight (S Y) ≤ 2 * Real.log H := by
  have hH : (100 : ℝ) ≤ H := by exact_mod_cast hY.large
  have hs : 4 * ((S Y).natAbs : ℝ) ≤ (H : ℝ)^2 + 16 := by exact_mod_cast hY.S_upper
  rw [Nat.cast_natAbs, Int.cast_abs] at hs
  have hle : max 1 |(S Y : ℝ)| ≤ (H : ℝ)^2 := by
    apply max_le <;> nlinarith
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at h
  norm_num at h
  exact h

/-- The slope equation prevents both coordinates from lying below H.
In particular at least one normalized coordinate has weight ≥ 1. -/
theorem axis :
    1 ≤ intLogHeight (T Y) / Real.log H ∨ 1 ≤ intLogHeight (S Y) / Real.log H := by
  have hH : (100 : ℝ) ≤ H := by exact_mod_cast hY.large
  have hs : 4 * (S Y : ℝ) = (H : ℝ)^2 - (T Y : ℝ) - 16 := by
    exact_mod_cast hY.slope
  have hw {x : ℤ} (hx : (H : ℝ) ≤ x) : 1 ≤ intLogHeight x / Real.log H := by
    rw [le_div_iff₀ hY.log_pos, one_mul]
    exact Real.log_le_log (by linarith) (hx.trans ((le_abs_self _).trans (le_max_right _ _)))
  by_cases ht : (H : ℝ) ≤ T Y
  · exact Or.inl (hw ht)
  · exact Or.inr (hw (by nlinarith))

#print axioms axis
#print axioms T_weight
#print axioms T_height
#print axioms S_height

end Buchi.S5.RootBounds
