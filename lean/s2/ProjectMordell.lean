import ProjectFront

open MvPolynomial Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2

/-- The physical projection is ordered (root, linear form). Its second
coordinate, not the selected root, controls the height of the window. -/
theorem Projected.low {R : Type} [CommRing R] {a : Fin 5 → R} {Y : S5.Roots}
    {H t : ℕ} {i : Fin 5} {F : MvPolynomial (Fin 2) ℤ}
    (p : Projected a Y H i t F) (hh : tower 216 ≤ H)
    (mit : MordellPlaneCurves.Statement) :
    ¬ HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) F)) := by
  intro hlarge
  let x : ℤ := Y i
  let z := ProjectChoice.Z t (fun j => (Y j : ℤ))
  have hp : eval ![(x : ℚ),(z : ℚ)] (map (algebraMap ℤ ℚ) F) = 0 := by
    have he : ![(x : ℚ),(z : ℚ)] = (algebraMap ℤ ℚ) ∘ ![x,z] := by
      funext j
      fin_cases j <;> simp
    rw [eval_map,he,← eval₂_comp,show eval ![x,z] F = 0 from p.actual,map_zero]
  have hdeg : (map (algebraMap ℤ ℚ) F).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  have hc : coeffLogSup F ≤ (B : ℝ) ^ (0 : ℕ) * L (Real.log H) := by
    rw [pow_zero,one_mul]
    exact (le_add_of_nonneg_left zero_le_one).trans p.height
  have hr := rationalMordell mit (hdeg.trans p.degree) hlarge
    (fun m => (coeffHeight_le F m).trans hc) hp
  have hH := (tower_pos 216).trans_le hh
  have hz : Real.log H ≤ absoluteLogHeight (z : ℚ) := by
    rw [integralLogHeight]
    apply Real.log_le_log (Nat.cast_pos.mpr hH)
    apply Nat.cast_le.mpr
    apply le_max_of_le_left
    exact Int.ofNat_le.mp (p.dominates.trans Int.le_natAbs)
  have hl := log_window hh
  have ha : 15 * (B : ℝ) ≤ 24000 * B := by gcongr; norm_num
  have hm := to_majorant ((dy_pos _).le.trans hl) (by positivity) ha (by decide : 0 ≤ 250)
  exact (absorb hl).not_ge ((hz.trans (le_max_right _ _)).trans (hr.trans hm))

#print axioms Projected.low
end Buchi.S2
