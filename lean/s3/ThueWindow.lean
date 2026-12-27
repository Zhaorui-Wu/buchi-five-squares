import ThueModel
import ThueHeight

open MvPolynomial Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Thue

variable {j : ℕ} {J : MvPolynomial (Fin 2) ℤ} {μ : ℤ}

theorem integerModel (hj : 4 ≤ j) (hJ : J.IsHomogeneous j) (hμ : μ ≠ 0)
    (hp : Squarefree (chart (map (algebraMap ℤ ℚ) J)))
    (hd : (chart (map (algebraMap ℤ ℚ) J)).natDegree = j) :
    HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers)
      (map (algebraMap ℤ ℚ) (J - C μ))) := by
  let f := algebraMap ℚ AlgebraicNumbers
  let g := algebraMap ℤ ℚ
  have he : (chart (map g J)).map f = chart (map f (map g J)) := by
    unfold chart
    rw [chart_base_change, show (fun i => (![Polynomial.X,1] i).map f) =
      ![Polynomial.X,1] by funext i; fin_cases i <;> simp]
  rw [map_sub, map_C, map_sub, map_C]
  refine thueModel hj ((hJ.map g).map f) (by simp [hμ]) ?_ ?_
  · rw [← he]
    exact (PerfectField.separable_iff_squarefree.mpr hp).map
  · rw [← he, Polynomial.natDegree_map]
    exact hd

private theorem coeffBound (hj : 4 ≤ j) (hJ : J.IsHomogeneous j) :
    coeffLogSup (J - C μ) ≤ max (coeffLogSup J) (Real.log |(μ:ℝ)|) := by
  let T := max (J.support.sup fun m => (J.coeff m).natAbs) 1
  have h : max ((J - C μ).support.sup fun m => ((J - C μ).coeff m).natAbs) 1 ≤
      max T μ.natAbs := by
    refine max_le (Finset.sup_le ?_) ((le_max_right _ _).trans (le_max_left _ _))
    intro m _
    rw [coeff_sub, coeff_C]
    split
    · have h0 : J.coeff 0 = 0 := hJ.coeff_eq_zero (by simp; omega)
      subst m
      simp [h0]
    · rw [sub_zero]
      by_cases hm : m ∈ J.support
      · exact le_trans (Finset.le_sup (f := fun m => (J.coeff m).natAbs) hm)
          ((le_max_left _ _).trans (le_max_left _ _))
      · simp [notMem_support_iff.mp hm]
  unfold coeffLogSup
  refine (Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h)).trans ?_
  have he : (μ.natAbs : ℝ) = |(μ : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [Nat.cast_max, he]
  rcases le_total (T:ℝ) |(μ:ℝ)| with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

/-- The high-degree normalization branch at the fixed window. The input
is the binary form, not an irreducibility or genus assertion over an
algebraic closure, nor a supplied plane model with bounded coefficients. -/
theorem binaryWindow (mit : MordellPlaneCurves.Statement) (N : ℕ → ℤ)
    {H a : ℕ} {r s Z W : ℤ}
    (hj : 4 ≤ j) (hj' : j ≤ B) (hJ : J.IsHomogeneous j) (hμ : μ ≠ 0)
    (hp : Squarefree (chart (map (algebraMap ℤ ℚ) J)))
    (hd : (chart (map (algebraMap ℤ ℚ) J)).natDegree = j)
    (hc : coeffLogSup J ≤ (B : ℝ)^48 * L (Real.log H))
    (hm : Real.log |(μ:ℝ)| ≤ (B : ℝ)^49 * L (Real.log H))
    (he : eval ![r,s] J = μ) (ha : a ≤ B) (hHZ : (H : ℤ) ≤ Z) (hW : W ≠ 0)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp ((B : ℝ)^47 * L (Real.log H))) :
    H < tower 216 := by
  have hrs : 0 < max |r| |s| := by
    by_contra! h
    have hr : r = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans h)
    have hs : s = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans h)
    have h0 : J.constantCoeff = 0 := hJ.coeff_eq_zero (by simp; omega)
    apply hμ
    rw [← he, hr, hs, show (![0,0] : Fin 2 → ℤ) = 0 by funext i; fin_cases i <;> rfl,
      eval_zero, h0]
  refine thueWindow mit N ((totalDegree_sub_C_le J μ).trans (hJ.totalDegree_le.trans hj'))
    (integerModel hj hJ hμ hp hd) ?_ ?_ ha hHZ hW hrs hz hn
  · refine (coeffBound hj hJ).trans (max_le (hc.trans ?_) hm)
    have hL := zero_le_one.trans (lambda_one (Real.log_natCast_nonneg H))
    have hB : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by decide)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide)) hL
  · rw [eval_map, show ![(r:ℚ),(s:ℚ)] = algebraMap ℤ ℚ ∘ ![r,s] by
      funext i; fin_cases i <;> simp, ← eval₂_comp, map_sub, he, eval_C, sub_self, map_zero]

#print axioms binaryWindow
end Buchi.S3.Thue
