import Mathlib

namespace Buchi.S5

/-- The coefficient box from interpolation costs at most a factor
of (2D+1)(D+1) in each coordinate. The stated numerical margin absorbs
both this and the lattice bound's factor (2D+1)^(2D+1). -/
theorem moment_size (D : ℕ) (t : ℤ) (c h : ℝ)
    (b : Fin (2*D+1) → ℕ) (x : Fin (2*D+1) → ℤ)
    (ht : 0 < t) (hb : ∀ r, b r ≤ D+1)
    (hx : ∀ r, |(x r : ℝ)| ≤ ((2*D+1 : ℕ):ℝ)^(2*D+1) * t * Real.exp (-4*c*h))
    (hmargin : ((2*D+1 : ℕ):ℝ)^(2*D+2) * (D+1 : ℝ) < Real.exp (2*c*h)) :
    |((∑ r, (b r : ℤ) * x r : ℤ) : ℝ)| ≤ t * Real.exp (-2*c*h) ∧
    (t : ℝ) * Real.exp (-2*c*h) ≤ t := by
  let n := 2*D+1
  have htn : (0:ℝ) ≤ t := by positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have hd : (1:ℝ) ≤ (D+1 : ℝ) := by simp
  have hpos : 0 ≤ 2*c*h := by
    apply Real.one_le_exp_iff.mp
    exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn : (1:ℝ) ≤ (n:ℝ)^(n+1)) hd).trans hmargin.le
  constructor
  · push_cast only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    let R : ℝ := (n:ℝ)^n * t * Real.exp (-4*c*h)
    calc
      _ ≤ ∑ r, |(b r : ℝ) * (x r : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (2*D+1), (D+1 : ℝ) * R := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast hb r) (hx r) (abs_nonneg _) (by positivity)
      _ = (n:ℝ)^(n+1) * (D+1 : ℝ) * t * Real.exp (-4*c*h) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        unfold R n
        ring
      _ ≤ Real.exp (2*c*h) * t * Real.exp (-4*c*h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmargin.le htn) (Real.exp_pos _).le
      _ = t * Real.exp (-2*c*h) := by
        rw [mul_comm _ (t : ℝ), mul_assoc, ← Real.exp_add]
        ring_nf
  · refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) htn).trans (mul_one _).le
    linarith

#print axioms moment_size
end Buchi.S5
