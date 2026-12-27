import Mathlib

namespace Buchi.S5
noncomputable section
open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

/-- A crude integral kernel bound with no rank hypothesis. Mathlib's
Siegel lemma also handles a zero matrix; we discard its dimension saving. -/
theorem shift_small_kernel {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : ℝ) (hB : 1 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (hr : 0 < Fintype.card ι) (hc : Fintype.card ι < Fintype.card κ) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ A.mulVec v = 0 ∧
      ∀ i, |(v i : ℝ)| ≤ ((Fintype.card κ:ℝ)*B)^(Fintype.card ι) := by
  obtain ⟨v,hv,hz,hn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hc hr
  have hAB : ‖A‖ ≤ B := by
    apply (Matrix.norm_le_iff (zero_le_one.trans hB)).mpr
    intro i j
    rw [Int.norm_eq_abs]
    exact hA i j
  have hdiff : (1:ℝ) ≤ (Fintype.card κ:ℝ) - Fintype.card ι := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast Nat.succ_le_of_lt hc
  have hk : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast (show 1 ≤ Fintype.card κ from hr.trans hc)
  have ha := one_le_mul_of_one_le_of_one_le hk (le_max_left (1:ℝ) ‖A‖)
  refine ⟨v,hv,hz,fun i => ?_⟩
  rw [← Int.norm_eq_abs]
  refine (norm_le_pi_norm v i).trans (hn.trans ?_)
  calc
    _ ≤ ((Fintype.card κ:ℝ)*max 1 ‖A‖)^((Fintype.card ι):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha (div_le_self (by positivity) hdiff)
    _ ≤ _ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (zero_le_one.trans ha)
        (mul_le_mul_of_nonneg_left (max_le hB hAB) (by positivity)) _

#print axioms shift_small_kernel
end
end Buchi.S5
