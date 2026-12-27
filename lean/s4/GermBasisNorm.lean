import GermBasisTower

/-! The bad-prime ideal has a norm bound in terms of the translated
roots only, also after embedding into the intermediate quadratic field. -/
open NumberField Module Buchi.S4.Window MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem log_norm_bound (z : 𝓞 K) (hz : z ≠ 0) {W : ℝ}
    (hw : ∀ ψ : K →+* ℂ, ‖ψ z‖ ≤ Real.exp W) :
    Real.log (Ideal.absNorm (Ideal.span {z}):ℝ) ≤ (finrank ℚ K:ℝ)*W := by
  classical
  have hn : (Ideal.absNorm (Ideal.span {z}):ℝ) = |(Algebra.norm ℚ (z:K):ℝ)| := by
    have h := FractionalIdeal.coeIdeal_absNorm (K := K) (Ideal.span {z})
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.absNorm_span_singleton] at h
    exact_mod_cast h.symm
  rw [hn]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hz) :
      Algebra.norm ℚ (z:K) ≠ 0)))).mpr
  rw [← Rat.cast_abs,← InfinitePlace.prod_eq_abs_norm,Real.exp_nat_mul,← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
  intro w _
  exact pow_le_pow_left₀ (apply_nonneg w _) ((InfinitePlace.le_iff_le _ _).mpr hw w) _

theorem translated_house (a : K) {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (ha : absoluteLogHeight a ≤ (B:ℝ)^68*l) :
    ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ Real.exp ((B:ℝ)^70*l) := by
  have hl' := zero_le_one.trans hl
  intro ψ
  apply (Window.NF.archHeight a ψ).trans
  apply Real.exp_le_exp.mpr
  have h : (finrank ℚ K:ℝ) ≤ (B:ℝ)^2 :=
    by exact_mod_cast hd.trans (by decide : 24*B ≤ B^2)
  have hh : Height.logHeight₁ a ≤ (B:ℝ)^68*l * (finrank ℚ K:ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp ha
  exact hh.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (B:ℝ)^68*l)).trans_eq
    (by ring))

theorem cubic_bad_norm (a b : 𝓞 K) (hn : 2*a*b*(a-b) ≠ 0)
    {l : ℝ} (hl : 1 ≤ l) (hd : finrank ℚ K ≤ 24*B)
    (ha : ∀ ψ : K →+* ℂ, ‖ψ a‖ ≤ Real.exp ((B:ℝ)^70*l))
    (hb : ∀ ψ : K →+* ℂ, ‖ψ b‖ ≤ Real.exp ((B:ℝ)^70*l)) :
    Real.log (Ideal.absNorm (Ideal.span {2*a*b*(a-b)}):ℝ) ≤ (B:ℝ)^74*l := by
  let H := (B:ℝ)^70*l
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hl
  have hh : 0 ≤ H := zero_le_one.trans hH
  have hw (ψ : K →+* ℂ) : ‖ψ ((2*a*b*(a-b):𝓞 K):K)‖ ≤ Real.exp (5*H) := by
    have hd' := (norm_sub_le (ψ a) (ψ b)).trans (add_le_add (ha ψ) (hb ψ))
    have he : (2:ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
    change ‖(ψ.comp (algebraMap (𝓞 K) K)) (2*a*b*(a-b))‖ ≤ _
    simp only [map_mul,map_sub,map_ofNat,RingHom.comp_apply,norm_mul,RCLike.norm_two]
    calc
      _ ≤ Real.exp H * Real.exp H * Real.exp H * (Real.exp H * Real.exp H) := by
        have hd'' : ‖ψ a - ψ b‖ ≤ Real.exp H * Real.exp H :=
          hd'.trans ((two_mul (Real.exp H)).symm.le.trans
            (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le))
        exact mul_le_mul (mul_le_mul (mul_le_mul he (ha ψ) (norm_nonneg _) (Real.exp_pos _).le)
          (hb ψ) (norm_nonneg _) (by positivity)) hd'' (norm_nonneg _) (by positivity)
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  refine (log_norm_bound _ hn hw).trans ?_
  have h : (finrank ℚ K:ℝ)*5 ≤ (B:ℝ)^4 :=
    by exact_mod_cast (Nat.mul_le_mul_right 5 hd).trans (by decide : 24*B*5 ≤ B^4)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h hh).trans_eq (by unfold H; ring)

#print axioms cubic_bad_norm
end
end Buchi.S4
