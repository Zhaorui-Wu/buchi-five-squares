import ProjectionFactorCode
open Polynomial
noncomputable section
namespace Buchi.S2.ProjectionFactor
local notation "P" => MvPolynomial (Fin 2) ℤ
local notation "Ix" => Fin 2 →₀ ℕ
variable {d : ℕ} {F G J : P} {W : ℝ}

/-- The complementary factor has a nonzero integer leading coefficient
after substitution. No assertion about primitivity is necessary. -/
theorem measure_lower (hg : G ≠ 0) (hd : G.totalDegree ≤ d) :
    1 ≤ (univariate d G).mahlerMeasure := by
  have hne : univariate d G ≠ 0 := by
    obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hg
    intro h
    have hc := recoverCoeff hd he
    rw [h,coeff_zero] at hc
    exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he) hc.symm
  have hm := natDegree_mem_support_of_nonzero hne
  rw [univariate_support hd] at hm
  obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hm
  apply Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [leadingCoeff,← heq,recoverCoeff hd he,Complex.norm_intCast]
  have hc := MvPolynomial.mem_support_iff.mp he
  exact_mod_cast (show 1 ≤ |G.coeff e| by have := abs_pos.mpr hc; omega)

private theorem binomial_exp {n : ℕ} (hn : n ≤ (d+1)^2) (i : ℕ) :
    (n.choose i:ℝ) ≤ Real.exp (((d:ℝ)+1)^2 * Real.log 2) := by
  apply (Nat.cast_le.mpr ((Nat.choose_le_two_pow n i).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,show ((d:ℝ)+1)^2 = (((d+1)^2:ℕ):ℝ) from by push_cast; rfl,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-- The final factor bound following (P) in §2. The nonzero eliminant
itself controls the degrees of both factors. -/
theorem factor_bound (hJ : J = F*G) (hne : J ≠ 0) (hd : J.totalDegree ≤ d)
    (hW : ∑ e ∈ J.support, |(J.coeff e:ℝ)| ≤ W) (e : Ix) :
    |(F.coeff e:ℝ)| ≤ Real.exp (((d:ℝ)+1)^2 * Real.log 2 + Real.log W) := by
  subst J
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hne
  have hdeg := hd
  rw [MvPolynomial.totalDegree_mul_of_isDomain hf hg] at hdeg
  have hF : F.totalDegree ≤ d := by omega
  have hG : G.totalDegree ≤ d := by omega
  by_cases he : e ∈ F.support
  · rw [← Complex.norm_intCast,← recoverCoeff hF he,Real.exp_add]
    apply (norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _
      (univariate d F) _ (measure_lower hg hG)).trans
    apply mul_le_mul (binomial_exp (univariate_degree hF) _) _
      (Polynomial.mahlerMeasure_nonneg _) (Real.exp_pos _).le
    rw [← map_mul]
    apply (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans
    rw [univariate_l1 hd]
    exact hW.trans (Real.le_exp_log W)
  rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_ne_iff] at he
  rw [he,Int.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

#print axioms factor_bound
end Buchi.S2.ProjectionFactor
