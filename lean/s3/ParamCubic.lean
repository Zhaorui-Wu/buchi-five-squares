import ParamFactor
import ParamPoint

open Polynomial Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

variable {P : ℤ[X]} {r s : ℤ}

theorem point_three (P : ℤ[X]) (x y : ℤ) :
    point 3 x y P = Cubic.J (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x y := by
  rw [point_sum]
  norm_num [Finset.sum_range_succ, Cubic.J]
  ring

theorem cubic_disc (hi : Irreducible P) (hd : P.natDegree = 3) :
    Cubic.disc (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) ≠ 0 := by
  apply Cubic.disc_ne
  intro x y h
  by_cases hy : y = 0
  · subst y
    have hc : P.coeff 3 ≠ 0 := by
      rw [← hd, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hi.ne_zero
    simpa [Cubic.J, hc] using h
  have hirr : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (hi.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hdeg := (mapDegree P).trans hd
  rw [← point_three] at h
  have he : MvPolynomial.eval ![(x:ℚ),(y:ℚ)] ((P.map (algebraMap ℤ ℚ)).homogenize 3) = 0 := by
    rw [homogenize_map, MvPolynomial.eval_map,
      show ![(x:ℚ),(y:ℚ)] = algebraMap ℤ ℚ ∘ ![x,y] by funext i; fin_cases i <;> simp,
      ← MvPolynomial.eval₂_comp, show MvPolynomial.eval ![x,y] (P.homogenize 3) = 0 from h,
      map_zero]
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  rw [eval_homogenize hdeg.le _ hy'] at he
  exact False.elim (hirr.not_isRoot_of_natDegree_ne_one (by omega)
    ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hy')))

private theorem tower_eq (n : ℕ) :
    AbcInequalityRationals.AbcStatement.tower 3 n = tower n := by
  simp [AbcInequalityRationals.AbcStatement.tower, tower]

private theorem cubicAbsorb {h : ℝ} (hh : 0 ≤ h) :
    (B : ℝ)^54 * L h + 12 * B * Real.log Cubic.K11 ≤ majorant h := by
  have hl := zero_le_one.trans (lambda_one hh)
  have hb : (B : ℝ)^54 ≤ dy K :=
    (pow_le_pow_left₀ (by positivity) B_bound _).trans
      ((dy_pow _ _).le.trans (dy_mono (by decide)))
  have hk : Cubic.K11 = (tower 210 : ℝ) := congrArg Nat.cast (tower_eq 210)
  rw [hk]
  unfold majorant
  apply add_le_add_left
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_right hb hl

theorem cubicWindow (abc : AbcInequalityRationals.Statement) (N : ℕ → ℤ)
    {H a : ℕ} {Z W : ℤ} (hi : Irreducible P) (hd : P.natDegree = 3)
    (hc : ∀ i, |(P.coeff i:ℝ)| ≤ Real.exp ((B:ℝ)^48 * L (Real.log H)))
    (hμ : point 3 r s P ≠ 0)
    (hm : Real.log |(point 3 r s P:ℝ)| ≤ (B:ℝ)^49 * L (Real.log H))
    (ha : a ≤ B) (hHZ : (H:ℤ) ≤ Z) (hW : W ≠ 0)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp ((B:ℝ)^47 * L (Real.log H))) :
    H < tower 216 := by
  by_contra! hbig
  have hh := Real.log_natCast_nonneg H
  have hH := (tower_pos 216).trans_le hbig
  have hZ : 0 < Z := lt_of_lt_of_le (by exact_mod_cast hH) hHZ
  have hlog : Real.log H ≤ Real.log Z :=
    Real.log_le_log (Nat.cast_pos.mpr hH) (by exact_mod_cast hHZ)
  rw [point_three] at hμ hm
  apply (absorb (log_window hbig)).not_ge
  refine hlog.trans (le_trans ?_ (cubicAbsorb hh))
  refine Cubic.cubicReturn abc N (by exact_mod_cast (show 128 ≤ B by decide))
    (lambda_one hh) (cubic_disc hi hd) hμ ?_ hm (by exact_mod_cast ha) hZ hW hz hn
  have hl := zero_le_one.trans (lambda_one hh)
  unfold Cubic.coeffMax
  rw [Real.log_le_iff_le_exp (by positivity)]
  simp only [Int.cast_max, Int.cast_abs, Int.cast_one]
  exact max_le (Real.one_le_exp (by positivity))
    (max_le (max_le (hc 3) (hc 2)) (max_le (hc 1) (hc 0)))

#print axioms cubicWindow
end Buchi.S3.Param
