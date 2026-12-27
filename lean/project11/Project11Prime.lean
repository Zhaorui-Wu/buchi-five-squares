import VanishingRules
import Project11Linked
import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem

/- Independent of Link06: source all three arithmetic proofs from Project 11.
The local proposition is named Source06 because the paper cites that project.
This bridge checks the full criterion, not just the bound on Q. -/
namespace Buchi.S11.Source06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem project11_null (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι κ φ : Type} (n k : ℕ) (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) (j : ℕ) :
    Arithmetic.null p K n k r τ γ U j = null p K n k r τ γ U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Arithmetic.null, null, ih]
    rfl

private theorem project11_criterion :
    @Arithmetic.IntegerPrimeVanishingCriterion = @IntegerPrimeVanishingCriterion := by
  funext ι κ φ _ _ _ n s k J₀ Q
  unfold Arithmetic.IntegerPrimeVanishingCriterion IntegerPrimeVanishingCriterion
  simp only [project11_null]
  rfl

theorem of_project11
    (h : Arithmetic.RationalAbc.UniformCriterionBudget Arithmetic.IntegerPrimeVanishingCriterion
      (Arithmetic.AbcPolynomialMethod.towerConstantsSize
        Arithmetic.AbcPolynomialMethod.arithmeticInProof_7)) : PrimeBudget := by
  rw [project11_criterion] at h
  exact h

#print axioms of_project11

theorem project11Prime : PrimeBudget :=
  of_project11 Arithmetic.AbcPolynomialMethod.cardConditionArithmetic_2

#print axioms Arithmetic.AbcPolynomialMethod.cardConditionArithmetic_2
#print axioms project11Prime
end Buchi.S11.Source06

namespace Buchi.Project11
theorem applyThree {P : Prop}
    (prove : AbcInequalityRationals.Statement → MordellPlaneCurves.Statement →
      Buchi.S11.Source06.PrimeBudget → P) : P :=
  prove abc mordell Buchi.S11.Source06.project11Prime

#print axioms applyThree
end Buchi.Project11
