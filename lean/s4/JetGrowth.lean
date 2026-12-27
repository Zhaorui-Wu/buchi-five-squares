import JetMain
import JetDegreeZero

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF.RR
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {E : IntermediateField ℚ AA} [Algebra E K] {p : Fin n → Polynomial E} {b : Row K}

/-- An initial shift only strengthens the estimate. The converse takes κ = 0. -/
def Row.Growth (b : Row K) (p : Fin n → Polynomial E) : Prop :=
  ∃ u w : Place K → ℝ, Effective u (localPlaneHeight p b.origin + Real.log 3) ∧
    Effective w (b.cost p) ∧
    ∀ a t, t ≤ b.order → v a (PowerSeries.coeff t b.ordinate) ≤ u a * w a ^ ((t:ℝ)/b.e)

theorem Row.puiseux_iff_growth : b.Puiseux p ↔ b.Growth p := by
  constructor
  · rintro ⟨κ,u,w,hu,hw,hz,h⟩
    refine ⟨u,w,hu,hw,fun a t ht => ?_⟩
    have hu' := zero_le_one.trans (hu.one a)
    rcases lt_or_ge t κ with h'|h'
    · rw [hz t h',map_zero]
      exact mul_nonneg hu' (Real.rpow_nonneg (zero_le_one.trans (hw.one a)) _)
    exact (h a t h' ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hw.one a) (sub_le_self _ (by positivity))) hu')
  · rintro ⟨u,w,hu,hw,h⟩
    refine ⟨0,u,w,hu,hw,by simp,fun a t _ ht => ?_⟩
    simpa using h a t ht

#print axioms Row.puiseux_iff_growth
end
end Buchi.S4.Window.NF.RR

open Module IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

open Buchi.S4.Window.NF Buchi.S4.Window.NF.RR

/-- Only local equations with a nonconstant jet and positive degree in the
base variable require a quantitative argument. -/
def PositiveJets : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E] (K : Type) [Field K]
    [NumberField K] [Algebra E K] (n : ℕ) (p : Fin n → Polynomial E) (b : Row K),
    0 < n → n ≤ B → (∀ i, (p i).natDegree ≤ n-i.val) →
    (planeGram p).det ≠ 0 → 0 < b.e → b.e ≤ B → b.order ≤ 6*B^3 →
    (∀ α, b.origin = some α → Polynomial.aeval α (planeGram p).det = 0) →
    b.LocalEquation p → 0 < localDegree p b.origin →
    (∃ i, 0 < i ∧ i ≤ b.order ∧ PowerSeries.coeff i b.ordinate ≠ 0) → b.Growth p

theorem PositiveJets.finite (g : PositiveJets) : FiniteEisenstein := by
  intro E _ K _ _ _ n p b hn hB hdeg hδ he he' hk hα h
  by_cases hd : localDegree p b.origin = 0
  · exact h.puiseux_zero hn he hd
  by_cases hz : ∀ i, 0 < i → i ≤ b.order → PowerSeries.coeff i b.ordinate = 0
  · exact h.flat hn he hz
  push Not at hz
  exact Row.puiseux_iff_growth.mpr
    (g E K n p b hn hB hdeg hδ he he' hk hα h (Nat.pos_of_ne_zero hd) hz)

#print axioms PositiveJets.finite
end
end Buchi.S4
