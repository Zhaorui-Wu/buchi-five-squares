import SpecializeRoot
import SpecializeDenominator

/-! The monic cubic of the integral frame. Use one common
archimedean coefficient bound and normalized height in the field of
the root. In particular no degree factor from the larger field occurs. -/
open NumberField Module Polynomial Buchi.S4.Window Buchi.S4.Window.NF
open MordellPlaneCurves.AbcStatement
namespace Buchi.S4
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

theorem integral_scalar_bound (x : K) (hi : IsIntegral ℤ x) {Y : ℝ}
    (hy : 0 ≤ Y) (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp Y) :
    absoluteLogHeight x ≤ Y := by
  let f : Fin 2 → K := ![x,1]
  have hb : tuple f ≤ Y := by
    apply integralBasisBound f hy
    · intro σ j
      fin_cases j
      · exact ha σ
      · change ‖σ (1:K)‖ ≤ _
        rw [map_one,norm_one]
        exact Real.one_le_exp_iff.mpr hy
    · intro j
      fin_cases j
      · exact hi
      · exact isIntegral_one
  unfold absoluteLogHeight
  rw [Height.logHeight₁_eq_logHeight,show ![x,1] = affine f ∘ some from rfl]
  exact (div_le_div_of_nonneg_right (Height.logHeight_comp_le _ _) (by positivity)).trans hb

private theorem cubic_complex (a b c d r : ℂ) {H : ℝ} (hH : 0 ≤ H)
    (ha : ‖a‖ ≤ Real.exp H) (hb : ‖b‖ ≤ Real.exp H)
    (hc : ‖c‖ ≤ Real.exp H) (hd : ‖d‖ ≤ Real.exp H)
    (he : r^3 + b*r^2 + (a*c)*r + a^2*d = 0) :
    ‖r‖ ≤ Real.exp ((3:ℕ) + 3*H) := by
  apply complexRoot ![a^2*d,a*c,b] (by positivity)
  · intro i
    fin_cases i
    · change ‖a^2*d‖ ≤ _
      rw [norm_mul,norm_pow,show 3*H = H+H+H by ring,Real.exp_add,Real.exp_add,← sq]
      gcongr
    · change ‖a*c‖ ≤ _
      rw [norm_mul]
      refine (mul_le_mul ha hc (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    · exact hb.trans (Real.exp_le_exp.mpr (by linarith))
  · simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,pow_one,mul_one]
    change r^3 + (a^2*d + (a*c)*r + b*r^2) = 0
    linear_combination he

variable [Algebra E K]

omit [NumberField E] [NumberField K] in
private theorem cubic_integral (A B₀ C D : 𝓞 E) (R : K)
    (he : R^3 + algebraMap E K (B₀:E)*R^2 +
      (algebraMap E K (A:E)*algebraMap E K (C:E))*R +
      algebraMap E K (A:E)^2 * algebraMap E K (D:E) = 0) : IsIntegral ℤ R := by
  let f : Fin 3 → 𝓞 E := ![A^2*D,A*C,B₀]
  apply isIntegral_trans (A := 𝓞 E)
  refine ⟨_,monic_X_pow_add (degree_sum_fin_lt f),?_⟩
  rw [← aeval_def]
  simp only [map_add,map_pow,aeval_X,map_mul,aeval_C,Fin.sum_univ_three,
    f,Fin.val_zero,Fin.val_one,Fin.val_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,pow_zero,pow_one,mul_one]
  change R^3 + (algebraMap E K (A:E)^2 * algebraMap E K (D:E) +
    (algebraMap E K (A:E) * algebraMap E K (C:E))*R + algebraMap E K (B₀:E)*R^2) = 0
  linear_combination he

theorem frame_root (A B₀ C D : 𝓞 E) (R : K) {l : ℝ}
    (hl : 1 ≤ l) (hE : finrank ℚ E ≤ B)
    (hA : absoluteLogHeight (A:E) ≤ (B:ℝ)^60*l)
    (hB : absoluteLogHeight (B₀:E) ≤ (B:ℝ)^60*l)
    (hC : absoluteLogHeight (C:E) ≤ (B:ℝ)^60*l)
    (hD : absoluteLogHeight (D:E) ≤ (B:ℝ)^60*l)
    (he : R^3 + algebraMap E K (B₀:E)*R^2 +
      (algebraMap E K (A:E)*algebraMap E K (C:E))*R +
      algebraMap E K (A:E)^2 * algebraMap E K (D:E) = 0) :
    IsIntegral ℤ R ∧ absoluteLogHeight R ≤ (B:ℝ)^68*l := by
  have hi := cubic_integral A B₀ C D R he
  have hl' := zero_le_one.trans hl
  refine ⟨hi, integral_scalar_bound R hi (by positivity) ?_⟩
  intro σ
  let ψ := σ.comp (algebraMap E K)
  let H := (B:ℝ)^61*l
  have h₁ : (1:ℝ) ≤ B := by exact_mod_cast (by decide : 1 ≤ B)
  have hp : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) hl
  have bound (x : E) (hx : absoluteLogHeight x ≤ (B:ℝ)^60*l) :
      ‖ψ x‖ ≤ Real.exp H := by
    apply (archHeight x ψ).trans
    apply Real.exp_le_exp.mpr
    have hh : Height.logHeight₁ x ≤ (B:ℝ)^60*l * (finrank ℚ E:ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)).mp hx
    exact hh.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hE)
      (by positivity : 0 ≤ (B:ℝ)^60*l)).trans_eq (by unfold H; ring))
  have hs := congrArg σ he
  simp only [map_add,map_mul,map_pow,map_zero] at hs
  refine (cubic_complex _ _ _ _ (σ R) (zero_le_one.trans hp) (bound _ hA) (bound _ hB)
    (bound _ hC) (bound _ hD) hs).trans (Real.exp_le_exp.mpr ?_)
  have h₆ : (6:ℝ) ≤ (B:ℝ)^7 := by exact_mod_cast (by decide : 6 ≤ B^7)
  calc
    _ ≤ 6*H := by push_cast; linarith
    _ ≤ (B:ℝ)^7 * H := mul_le_mul_of_nonneg_right h₆ (zero_le_one.trans hp)
    _ = _ := by unfold H; ring

#print axioms frame_root
end
end Buchi.S4
