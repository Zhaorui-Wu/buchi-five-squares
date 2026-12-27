import TailTypes
import MeanMargins

namespace Buchi.S6.Tail
noncomputable section

def numerator : ℕ :=
  ∑ j ∈ Finset.range 21, Nat.choose 42 j * 8240^j * 1761^(42-j)

def quick : ℤ :=
  Strips.sum 21 fun j => (Strips.choose 42 j : ℤ) * 8240^j * 1761^(42-j)

theorem numerator_cast : (numerator:ℝ) = quick := by
  rw [numerator, Nat.cast_sum, quick, Strips.sum_cast]
  apply Finset.sum_congr rfl
  intro j hj
  have hf (t : ℕ) : Strips.fact t = Nat.factorial t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Strips.fact, Nat.factorial_succ, ih]
  have h : Strips.choose 42 j = Nat.choose 42 j := by
    have := Finset.mem_range.mp hj
    rw [Strips.choose, hf, hf, hf, Nat.choose_eq_factorial_div_factorial (show j ≤ 42 by omega)]
  rw [h]
  push_cast
  rfl

theorem improved : (numerator:ℝ) / 10000^42 ≤ 334 / 10^9 ∧
    (334:ℝ) / 10^9 ≤ Strips.lostFraction := by
  have h : (quick:ℝ) * 10^9 ≤ 334 * 10000^42 := by
    exact_mod_cast (show quick * 10^9 ≤ 334 * 10000^42 by decide +kernel)
  have h' : (334:ℝ) * 10000^42 ≤ (Strips.tail:ℝ) * 10^9 := by
    exact_mod_cast (show 334 * 10000^42 ≤ Strips.tail * 10^9 by decide +kernel)
  rw [numerator_cast, Strips.lostFraction, div_le_div_iff₀ (by norm_num) (by norm_num),
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  exact ⟨h, by linarith only [h']⟩

#print axioms improved
end
end Buchi.S6.Tail
