import ContactMarks
namespace Buchi.S7

def divisorOrder : ℕ := (801880 * BuchiS8.A) / 1000000 - 24

theorem divisor_floor : divisorOrder + 24 = (801880 * BuchiS8.A) / 1000000 := by
  decide +kernel

theorem divisor_cut (p : ℕ) : (divisorOrder + 24) * p ^ 21 ≤ Buchi.S6.squareOrder p := by
  rw [divisor_floor, Buchi.S6.squareOrder, Nat.le_div_iff_mul_le (by decide)]
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)

end Buchi.S7
