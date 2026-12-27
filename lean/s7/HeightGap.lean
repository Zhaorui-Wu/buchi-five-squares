import DivisorOrder
import Constants

namespace Buchi.S7
noncomputable section
local notation "A₇" => BuchiS8.A
local notation "a₇" => Buchi.S10.a
local notation "b₇" => divisorOrder

theorem exact_height_gap : 5*b₇ = 4*A₇ + 6*a₇ + 481 := by decide +kernel

theorem contact_slack : (b₇:ℝ) ≤ 2 * (10.83 / 27) * (A₇:ℝ) := by
  have h : 2700 * b₇ ≤ 2166 * A₇ := by decide +kernel
  have hr : 2700 * (b₇:ℝ) ≤ 2166 * (A₇:ℝ) := by exact_mod_cast h
  linarith only [hr]

/-- After losing at most one unit at the prime 2, the first cap still
exceeds the worst low-charge cost by at least 479. -/
theorem height_gap (r W h : ℝ) (hr : r ≤ 1)
    (hw : 4 + r - 12/h ≤ W) (hl : 12*(b₇:ℝ)/h ≤ 1) :
    4*(A₇:ℝ) - 2*(1-r)*(10.83/27)*(A₇:ℝ) + 6*(a₇:ℝ) + 479 ≤ (b₇:ℝ)*W - 1 := by
  have hg : 5*(b₇:ℝ) = 4*(A₇:ℝ) + 6*(a₇:ℝ) + 481 := by exact_mod_cast exact_height_gap
  have he := mul_le_mul_of_nonneg_left contact_slack (sub_nonneg.mpr hr)
  have hf := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg b₇)
  rw [mul_sub, ← mul_div_assoc, mul_comm (b₇:ℝ) 12] at hf
  linarith only [hg,he,hf,hl]

#print axioms height_gap
end
end Buchi.S7
