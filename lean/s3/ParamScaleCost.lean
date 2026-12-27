import ParamHeight

/-! Integral polynomial cost model: Mahler measure is multiplicative and
never decreases on passing from a nonzero integral divisor to its multiple.
This handles cancellations before and after clearing rational scales. -/

open Polynomial Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

local notation "fℂ" => Int.castRingHom ℂ

structure Controlled (P : ℤ[X]) (d : ℕ) (M : ℝ) : Prop where
  degree : P.natDegree ≤ d
  measure : (P.map fℂ).mahlerMeasure ≤ Real.exp M

variable {P Q : ℤ[X]} {m n : ℕ} {M N l : ℝ}

theorem Controlled.mono (h : Controlled P m M) (hn : m ≤ n) (hb : M ≤ N) :
    Controlled P n N :=
  ⟨h.degree.trans hn, h.measure.trans (Real.exp_le_exp.mpr hb)⟩

theorem Controlled.mul (h : Controlled P m M) (g : Controlled Q n N) :
    Controlled (P*Q) (m+n) (M+N) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree), ?_⟩
  rw [Polynomial.map_mul, mahlerMeasure_mul, Real.exp_add]
  exact mul_le_mul h.measure g.measure (mahlerMeasure_nonneg _) (by positivity)

theorem Controlled.pow (h : Controlled P m M) (i : ℕ) :
    Controlled (P^i) (i*m) ((i:ℝ)*M) := by
  induction i with
  | zero => constructor <;> simp
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem Controlled.factor (h : Controlled P m M) (hp : P ≠ 0) (hd : Q ∣ P) :
    Controlled Q m M := by
  refine ⟨(natDegree_le_of_dvd hd hp).trans h.degree, le_trans ?_ h.measure⟩
  obtain ⟨R,rfl⟩ := hd
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _)
    (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hp))

private theorem castNorm (P : ℤ[X]) (i : ℕ) :
    ‖(P.map fℂ).coeff i‖ = |(P.coeff i:ℝ)| := by simp

theorem Controlled.coeff (h : Controlled P m M) (i : ℕ) :
    |(P.coeff i:ℝ)| ≤ Real.exp (m + M) := by
  rw [← castNorm, Real.exp_add]
  refine (norm_coeff_le_choose_mul_mahlerMeasure _ _).trans
    (mul_le_mul ?_ h.measure (mahlerMeasure_nonneg _) (by positivity))
  calc
    _ ≤ (2:ℝ)^m := by
      exact_mod_cast (Nat.choose_le_two_pow (P.map fℂ).natDegree i).trans
        (Nat.pow_le_pow_right (by decide) (natDegree_map_le.trans h.degree))
    _ ≤ _ := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem controlledOfCoeffs (hd : P.natDegree ≤ m)
    (h : ∀ i, |(P.coeff i:ℝ)| ≤ Real.exp M) : Controlled P m (m + M) := by
  refine ⟨hd,(mahlerMeasure_le_sum_norm_coeff _).trans ?_⟩
  rw [sum_over_range' _ (by simp) (m+1) (Nat.lt_succ_of_le (natDegree_map_le.trans hd)),
    Real.exp_add]
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), Real.exp M :=
      Finset.sum_le_sum fun i _ => (castNorm P i).le.trans (h i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

theorem controlledConst {c : ℤ} (h : |(c:ℝ)| ≤ Real.exp M) :
    Controlled (C c) 0 M := by
  refine ⟨by simp, ?_⟩
  rw [Polynomial.map_C, mahlerMeasure_const]
  simpa using h

end Buchi.S3.Param
