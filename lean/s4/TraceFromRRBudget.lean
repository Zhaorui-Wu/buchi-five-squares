import TraceFromRRJet

open NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K] {k i j : ℕ} {l : ℝ}

theorem jetCost (hl : 1 ≤ l) (hk : k ≤ 6*B^3) (hi : i ≤ 4*B^2+8) (hj : j ≤ B) :
    (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5*l) +
      (j:ℝ)*(k+1+((B:ℝ)^9*l + k*((B:ℝ)^9*l)))) ≤ (B:ℝ)^14*l := by
  have h : (k:ℝ)+1 + ((i:ℝ)*(k+1+(B:ℝ)^5) +
      (j:ℝ)*(k+1+((B:ℝ)^9 + k*(B:ℝ)^9))) ≤ (B:ℝ)^14 := by
    have hw : k+1 + (i*(k+1+B^5) + j*(k+1+(B^9 + k*B^9))) ≤ B^14 := by
      apply le_trans _ (by decide +kernel :
        6*B^3+1 + ((4*B^2+8)*(6*B^3+1+B^5) + B*(6*B^3+1+(B^9 + 6*B^3*B^9))) ≤ B^14)
      gcongr
    exact_mod_cast hw
  have hx : (k:ℝ)+1 ≤ (k+1 : ℝ)*l := le_mul_of_one_le_right (by positivity) hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl))
  calc
    _ ≤ ((k:ℝ)+1)*l + ((i:ℝ)*((k+1)*l+(B:ℝ)^5*l) +
        (j:ℝ)*((k+1)*l+((B:ℝ)^9*l + k*((B:ℝ)^9*l)))) := by gcongr
    _ = _ := by ring

/-- Entry of the branch-vanishing matrix at order r. The factor X^s
allows either ordinary finite rows or the homogenized rows at infinity. -/
theorem jetEntry {z y : PowerSeries K} (hl : 1 ≤ l) (hk : k ≤ 6*B^3)
    (hi : i ≤ 4*B^2+8) (hj : j ≤ B)
    (hz : Jet z k ((B:ℝ)^5*l)) (hy : Jet y k ((B:ℝ)^9*l + k*((B:ℝ)^9*l)))
    (s r : ℕ) (hr : r ≤ k) :
    absoluteLogHeight (PowerSeries.coeff r (PowerSeries.X^s * (z^i*y^j))) ≤ (B:ℝ)^14*l :=
  (((hz.pow i).mul (hy.pow j)).shiftHeight s r hr).trans (jetCost hl hk hi hj)

#print axioms jetEntry
end Buchi.S4.Window.NF.RR
