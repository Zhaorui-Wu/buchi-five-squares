import IntegralMean
import LatticeGap

noncomputable section
namespace Buchi.S6.Strips
def errorRatio : ℝ := (eNum : ℝ) / eDen
def lostFraction : ℝ := 1.01 * (tail : ℝ) / (10000:ℝ)^42

theorem error_bound : errorRatio ≤ 1 / 10^40 := by
  have hd : 0 < (eDen:ℝ) := by exact_mod_cast (show 0 < eDen by decide +kernel)
  rw [errorRatio, div_le_div_iff₀ hd (by norm_num), one_mul]
  exact_mod_cast transfer.2.2.le

theorem loss_bound : 1460 * lostFraction ≤ 2458748 / 10^9 := by
  have h : (tNum:ℝ) * 10^9 < 2458748 * (tDen:ℝ) := by exact_mod_cast discarded
  simp only [tNum, tDen, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  rw [lostFraction, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]
end Buchi.S6.Strips

namespace Buchi.S6.Lattice
variable (p : ℕ) [Fact p.Prime]

theorem mean_budget
    (hs : (Strips.paperMean - Strips.errorRatio) * (arrays p).card ≤ signedSum p) :
    (2762969 / 10^9 - 1 / 10^40 : ℝ) * (arrays p).card ≤ signedSum p :=
  le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub Strips.paper_mean_lower Strips.error_bound) (Nat.cast_nonneg _)) hs

theorem tail_budget
    (hs : ((discarded p).card : ℝ) ≤ Strips.lostFraction * (arrays p).card) :
    (1460:ℝ) * (discarded p).card ≤ (2458748 / 10^9 : ℝ) * (arrays p).card := by
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1460)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right Strips.loss_bound (Nat.cast_nonneg _)

#print axioms mean_budget
#print axioms tail_budget
end Buchi.S6.Lattice
end
