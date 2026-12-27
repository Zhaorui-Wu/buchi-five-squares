import MordellReturnWindow

open Polynomial Buchi.S4
noncomputable section
namespace Buchi.S3.Param

variable {P W : ℤ[X]} {a : ℕ} {M d L : ℝ}

theorem factor_bound (hW : W ≠ 0) (hd : W.natDegree ≤ a)
    (hc : ∀ i, |(W.coeff i : ℝ)| ≤ Real.exp M)
    (hP : P ∣ W) (i : ℕ) :
    |(P.coeff i : ℝ)| ≤ 2^a * (((a:ℝ)+1) * Real.exp M) := by
  obtain ⟨Q,hq⟩ := hP
  have hQ : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ hW : P * Q ≠ 0)
  let f := Int.castRingHom ℂ
  have hn (R : ℤ[X]) (m : ℕ) : ‖(R.map f).coeff m‖ = |(R.coeff m : ℝ)| := by
    simp [coeff_map, f]
  have he := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (P.map f) (Q.map f) (one_le_mahlerMeasure_of_ne_zero hQ)
  rw [hn, ← Polynomial.map_mul, ← hq] at he
  have hdeg := (natDegree_le_of_dvd (show P ∣ W from ⟨Q,hq⟩) hW).trans hd
  refine he.trans (mul_le_mul ?_ (mahlerMeasure_le_sum_norm_coeff _ |>.trans ?_)
    (mahlerMeasure_nonneg _) (by positivity))
  · exact_mod_cast (Nat.choose_le_two_pow (P.map f).natDegree i).trans
      (Nat.pow_le_pow_right (by decide) (natDegree_map_le.trans hdeg))
  · rw [sum_over_range' _ (by simp) (a+1) (Nat.lt_succ_of_le (natDegree_map_le.trans hd))]
    calc
      _ ≤ ∑ _i ∈ Finset.range (a+1), Real.exp M :=
        Finset.sum_le_sum fun m _ => (hn W m).le.trans (hc m)
      _ = _ := by simp

theorem logSup_le (h : ∀ i, |(P.coeff i : ℝ)| ≤ Real.exp M) (hM : 0 ≤ M) (n : ℕ) :
    coeffLogSup (P.homogenize n) ≤ M := by
  unfold coeffLogSup
  rw [Real.log_le_iff_le_exp (by positivity), Nat.cast_max, Nat.cast_one]
  refine max_le ?_ (Real.one_le_exp hM)
  rw [← Nat.le_floor_iff (Real.exp_pos M).le]
  refine Finset.sup_le ?_
  intro m _
  rw [Nat.le_floor_iff (Real.exp_pos M).le, coeff_homogenize]
  split
  · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact h _
  · simp [Real.exp_nonneg]

end Buchi.S3.Param
