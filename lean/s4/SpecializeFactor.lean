import SpecializeHouse
open Polynomial
noncomputable section
namespace Buchi.S4.Window.NF

variable {K : Type} [Field K] {k : ℕ}

/-- The quotient does not increase degree; this includes a zero dividend. -/
theorem quotientDegree {p q : Polynomial K} (hp : p ≠ 0)
    (h : (p*q).natDegree ≤ k) : q.natDegree ≤ k := by
  by_cases hq : q = 0
  · simp [hq]
  rw [Polynomial.natDegree_mul hp hq] at h
  exact (Nat.le_add_left _ _).trans h

/-- At nonarchimedean places charge the leading coefficient of p on
the left. Gauss multiplicativity costs no factor depending on degree. -/
theorem quotientFinite (p q : Polynomial K) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (a : K) (i : ℕ)
    (h : ∀ j, v (a * (p*q).coeff j) ≤ 1) :
    v (a * (p.leadingCoeff * q.coeff i)) ≤ 1 := by
  have hle (f : Polynomial K) (j) : v (f.coeff j) ≤ f.gaussNorm v 1 := by
    simpa using f.le_gaussNorm v (by norm_num : (0:ℝ) ≤ 1) j
  rw [map_mul,map_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hle p p.natDegree) (hle q i)
    (v.nonneg _) (p.gaussNorm_nonneg v zero_le_one)) (v.nonneg a)).trans
  rw [← Polynomial.gaussNorm_mul hv zero_lt_one]
  obtain ⟨j,hj⟩ := Polynomial.exists_eq_gaussNorm v 1 (p*q)
  rw [hj,one_pow,mul_one,← map_mul]
  exact h j

private theorem binomialBound {n : ℕ} (h : n ≤ k) (i : ℕ) :
    (n.choose i:ℝ) ≤ Real.exp k := by
  apply (Nat.cast_le.mpr (Nat.choose_le_two_pow n i)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans _ (Real.exp_le_exp.mpr (Nat.cast_le.mpr h))
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _

/-- The archimedean analogue uses Landau's estimate and multiplicativity
of Mahler measure. It does not require p to be monic. -/
theorem quotientArch (p q : Polynomial ℂ) (i : ℕ) {Y : ℝ}
    (hq : q.natDegree ≤ k) (hk : (p*q).natDegree ≤ k)
    (h : ∀ j, ‖(p*q).coeff j‖ ≤ Real.exp Y) :
    ‖p.leadingCoeff * q.coeff i‖ ≤ Real.exp (k + ((k+1) + Y)) := by
  have hm : (p*q).mahlerMeasure ≤ Real.exp ((k+1) + Y) := by
    apply (p*q).mahlerMeasure_le_sum_norm_coeff.trans
    rw [Polynomial.sum_over_range' _ (by simp) (k+1) (Nat.lt_succ_of_le hk),Real.exp_add]
    apply (Finset.sum_le_sum (s := Finset.range (k+1)) (fun j _ => h j)).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((k:ℝ)+1)])
      (Real.exp_pos _).le
  rw [norm_mul,Real.exp_add]
  apply (mul_le_mul p.leadingCoeff_le_mahlerMeasure (q.norm_coeff_le_choose_mul_mahlerMeasure i)
    (norm_nonneg _) ((norm_nonneg _).trans p.leadingCoeff_le_mahlerMeasure)).trans
  rw [mul_left_comm,← mahlerMeasure_mul]
  exact mul_le_mul (binomialBound hq i) hm
    ((norm_nonneg _).trans (p*q).leadingCoeff_le_mahlerMeasure) (Real.exp_pos _).le

#print axioms quotientArch
#print axioms quotientFinite
end Buchi.S4.Window.NF
