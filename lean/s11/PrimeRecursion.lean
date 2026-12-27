import NullStep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S11.PrimeRecursion
noncomputable section

/- Literal excerpt, RulesDep.lean:97–105 at 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
   Replays definitions only; there is no assumption of a vanishing theorem. -/
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def submoduleInProof_15 (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) : Submodule K (idealMvPowerSeries K fun _ : ι => n) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ℕ → Submodule K (idealMvPowerSeries K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ submoduleDep p _ K 1 k ⊓ submoduleDep p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k r ⊔ null r τ γ U j) * submoduleDep p _ K 1 k
end

theorem null_step (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type}
    (n k : ℕ) (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n)
    (j : ℕ) :
    null p K n k r τ γ U (j+1) =
      advance (null p K n k r τ γ U j) (submoduleInProof_15 p K n k r)
        (submoduleDep p _ K 1 k) (submoduleDep p _ K τ (γ j)) (U j) := by
  rw [null]
  rfl

#print axioms null_step
end
end Buchi.S11.PrimeRecursion
