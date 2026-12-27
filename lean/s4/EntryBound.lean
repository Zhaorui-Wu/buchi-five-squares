import TraceFromRRInput

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {E : IntermediateField ℚ AA} [Algebra E K] {p : Fin n → Polynomial E} {b : Row K}

/-- Individual coefficient heights suffice. Each coefficient is allowed
to have a different majorant, with no a priori common set of places. -/
def Row.EntryBound (b : Row K) (p : Fin n → Polynomial E) : Prop :=
  ∀ l : ℝ, 1 ≤ l → localPlaneHeight p b.origin ≤ (B:ℝ)^7*l →
    ∀ t, t ≤ b.order → absoluteLogHeight (PowerSeries.coeff t b.ordinate) ≤ (B:ℝ)^14*l

theorem Row.Puiseux.entries (hp : b.Puiseux p) (hn' : 0 < n) (hn : n ≤ B)
    (hd : localDegree p b.origin ≤ B) (he : 0 < b.e) (he' : b.e ≤ B)
    (hk : b.order ≤ 6*B^3) : b.EntryBound p := by
  intro l hl hP t ht
  obtain ⟨κ,u,w,hu,hw,hz,hc⟩ := hp
  obtain ⟨h₁,h₂⟩ := puiseuxCost hl hn' hn hd he' hP
  have hc' : (B:ℝ)^9 + (t:ℝ)*(B:ℝ)^9 ≤ (B:ℝ)^14 := by
    exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_right (B^9) (ht.trans hk)) (B^9)).trans
      (by decide +kernel : B^9 + (6*B^3)*B^9 ≤ B^14)
  have hu' := hu.mono h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hl))
  rw [add_mul, mul_assoc (t:ℝ)]
  apply (hu'.mul ((hw.mono h₂).pow t)).height
  intro a
  have hw' := hw.one a
  have hz' := zero_le_one.trans (hu.one a)
  by_cases h : t < κ
  · rw [hz t h,map_zero]
    exact mul_nonneg hz' (pow_nonneg (zero_le_one.trans hw') _)
  apply (hc a t (not_lt.mp h) ht).trans
  apply mul_le_mul_of_nonneg_left _ hz'
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hw'
  exact (sub_le_self _ (by positivity)).trans
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ b.e from he)))

#print axioms Row.Puiseux.entries
end Buchi.S4.Window.NF.RR
