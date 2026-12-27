import MordellPlaneCurves

/-! The arithmetic interface of §4.11. The imported Project 11 public statement
is a proposition, never an axiom here. The descent must supply the geometric
certificate for the actual equation and a point over the physical projection. -/

open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial

namespace Buchi.S4

theorem rationalMordell (mit : MordellPlaneCurves.Statement)
    {D : ℕ} {G : MvPolynomial (Fin 2) ℚ} {η : ℝ} {ξ w : ℚ}
    (hdeg : G.totalDegree ≤ D)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) G))
    (hc : ∀ m, absoluteLogHeight (G.coeff m) ≤ η)
    (hp : eval ![ξ,w] G = 0) :
    max (absoluteLogHeight ξ) (absoluteLogHeight w) ≤
      (15 * (D : ℝ)) ^ (2 * 10 ^ 9 : ℕ) * (1 + η) +
      (15 * (D : ℝ)) ^ (4 * 10 ^ 16 : ℕ) := by
  unfold MordellPlaneCurves.Statement
    MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le at mit
  simpa only [Module.finrank_self, Nat.cast_one, mul_one, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, add_zero] using
    mit D ℚ (algebraMap ℚ AlgebraicNumbers) G η hdeg hG hc ξ w hp

theorem integralLogHeight (z : ℤ) :
    absoluteLogHeight (z : ℚ) = Real.log ((max z.natAbs 1 : ℕ) : ℝ) := by
  simp [absoluteLogHeight, Rat.logHeight₁_eq_log_max]

/-- The log-sup bound on a primitive integer vector, with a coordinate 1
adjoined. Primitivity is unnecessary in the direction used here. -/
noncomputable def coeffLogSup (G : MvPolynomial (Fin 2) ℤ) : ℝ :=
  Real.log ((max (G.support.sup fun m => (G.coeff m).natAbs) 1 : ℕ) : ℝ)

theorem coeffHeight_le (G : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    absoluteLogHeight ((map (algebraMap ℤ ℚ) G).coeff m) ≤ coeffLogSup G := by
  rw [coeff_map, algebraMap_int_eq, eq_intCast, integralLogHeight]
  apply Real.log_le_log (by positivity)
  apply Nat.cast_le.mpr
  apply max_le_max _ le_rfl
  by_cases hm : m ∈ G.support
  · exact Finset.le_sup (f := fun m => (G.coeff m).natAbs) hm
  · simp [notMem_support_iff.mp hm]

theorem integralModelReturn (mit : MordellPlaneCurves.Statement)
    {D H ξ : ℕ} {G : MvPolynomial (Fin 2) ℤ} {η : ℝ} {w : ℚ}
    (hdeg : G.totalDegree ≤ D)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ η)
    (hp : eval ![(ξ : ℚ), w] (map (algebraMap ℤ ℚ) G) = 0)
    (hH : 0 < H) (hξ : H ≤ ξ) :
    Real.log H ≤ (15 * (D : ℝ)) ^ (2 * 10 ^ 9 : ℕ) * (1 + η) +
      (15 * (D : ℝ)) ^ (4 * 10 ^ 16 : ℕ) := by
  have : NeZero ξ := ⟨(hH.trans_le hξ).ne'⟩
  have hx : absoluteLogHeight (ξ : ℚ) = Real.log ξ := by
    simp [absoluteLogHeight, Rat.logHeight₁_natCast]
  have hd : (map (algebraMap ℤ ℚ) G).totalDegree ≤ G.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  refine le_trans ?_ (rationalMordell mit (hd.trans hdeg) hG
    (fun m => (coeffHeight_le G m).trans hc) hp)
  apply le_trans _ (le_max_left _ _)
  rw [hx]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hξ)

#print axioms integralModelReturn
end Buchi.S4
