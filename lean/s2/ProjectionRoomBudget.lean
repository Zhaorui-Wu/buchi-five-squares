import ProjectionFactorWindow

/-! Retain enough of the cubic allowance in (P) for the final
choice of an integral linear projection in §4.1. -/
open Real Buchi.S4 Buchi.S4.Window
namespace Buchi.S2.ProjectionFactor
noncomputable section

theorem budget_room {m : ℕ} (hm : 2^21 ≤ m) (β : ℝ) :
    (((16*m:ℕ):ℝ)+1)^2 * log 2 + log (W m β) + 1 + 3*(((16*m:ℕ):ℝ))^2 ≤
      (m:ℝ)^3 + 8*β := by
  have hm₀ : (1400:ℝ) ≤ m := by exact_mod_cast (by omega : 1400 ≤ m)
  have hm' : (0:ℝ) < m := by linarith
  have hlog : (m:ℝ)*log m ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self hm'.le) hm'.le
  have hc : 201*(m:ℝ)^2 + 324*(m:ℝ)^2 + 24*m + 1 + 3*(((16*m:ℕ):ℝ))^2 ≤
      (m:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hm₀ (sq_nonneg (m:ℝ))]
  have hf : (0:ℝ) < (m+8).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [W,log_mul (by positivity) (by positivity),log_mul hf.ne' (exp_pos _).ne',log_exp,
    log_pow,Nat.cast_mul 8 m,Nat.cast_ofNat]
  linarith only [hc,hlog,log_binomial hm,log_factorial hm,
    mul_le_mul_of_nonneg_left (log_radical hm) hm'.le]

theorem coeffLogSup_room {F J : MvPolynomial (Fin 2) ℤ} (h : ℝ)
    (hdiv : F ∣ J) (hne : J ≠ 0) (hd : J.totalDegree ≤ B)
    (hW : ∑ e ∈ J.support, |(J.coeff e:ℝ)| ≤
      W (16*M) (dy 194 ^ 4 * (1 + 4*c*h))) :
    1 + coeffLogSup F + 3*(B:ℝ)^2 ≤ L h := by
  let β := dy 194 ^ 4 * (1 + 4*c*h)
  have hb : ((B:ℝ)+1)^2 * log 2 + log (W (16*M) β) + 1 + 3*(B:ℝ)^2 ≤ L h := by
    have hh := budget_room (by decide +kernel : 2^21 ≤ 16*M) β
    rw [show 16*(16*M) = B by decide +kernel, Nat.cast_mul 16 M, Nat.cast_ofNat] at hh
    exact hh.trans_eq (by unfold L β; ring)
  obtain ⟨G,hJ⟩ := hdiv
  have hF : F ≠ 0 := left_ne_zero_of_mul (hJ ▸ hne : F*G ≠ 0)
  obtain ⟨e,he,hs⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF)
    (fun e => (F.coeff e).natAbs)
  have hp := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp he)
  rw [coeffLogSup,hs,max_eq_left hp,add_comm 1]
  refine le_trans (add_le_add (add_le_add ?_ le_rfl) le_rfl) hb
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact factor_bound hJ hne hd hW e

#print axioms coeffLogSup_room
end
end Buchi.S2.ProjectionFactor
