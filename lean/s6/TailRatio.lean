import TailNumeric
import TailHyper
import TailChoose

namespace Buchi.S6.Tail
noncomputable section

/-- Cancel the total count of divider choices before passing to real numbers. -/
theorem ratio (n m l a b : ℕ) (hn : 0 < n) (hl : l ≤ m)
    (h1 : 1000*l ≤ 824*n) (h2 : 10000*(m-l) ≤ 1761*n)
    (h : (n+42).choose 42 * b ≤ (rare m l).card * a) :
    (b:ℝ) ≤ 334 / 10^9 * a := by
  have h0 : 0 < (n+42).choose 42 := Nat.choose_pos (by omega)
  have hb : b * 10000^42 ≤ numerator * a := by
    refine Nat.le_of_mul_le_mul_left ?_ h0
    calc
      _ = ((n+42).choose 42 * b) * 10000^42 := (mul_assoc ..).symm
      _ ≤ (hyper m l * a) * 10000^42 :=
        Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ (rare_le m l hl)))
      _ = (hyper m l * 10000^42) * a := Nat.mul_right_comm ..
      _ ≤ ((n+42).choose 42 * numerator) * a := Nat.mul_le_mul_right _ (hyper_bound n l m hn hl h1 h2)
      _ = _ := mul_assoc ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_right improved.1 (Nat.cast_nonneg a))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  exact_mod_cast hb

#print axioms ratio
end
end Buchi.S6.Tail
