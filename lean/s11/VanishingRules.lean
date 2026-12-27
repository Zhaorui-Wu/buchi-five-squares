import PrimeRecursion
import Source06
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

/- Project 06 at 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
   Only the statement is replayed here. No assertion of the upstream
   theorem is introduced into the local environment. -/
namespace Buchi.S11.Source06
noncomputable section
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

-- P/Framework/PrimePowerFiltrations/AsymptoticGeometry/WeightedProjectiveModel.lean:20
namespace ResidueGeometry
variable (p : ℕ) [Fact p.Prime]
abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)
end ResidueGeometry

-- P/AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean:14,97–120
def intLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)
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
def CharZeroCondition {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * intLogHeight (F.coeff a) ≤ J

def IntegerPrimeVanishingCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, CharZeroCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0

-- P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean:30–33
namespace RationalAbc
def UniformCriterionBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)
end RationalAbc

/-- The exact proposition of Arithmetic.AbcPolynomialMethod.cardConditionArithmetic_2
in P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean:32. -/
def PrimeBudget : Prop := RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion
  (towerConstantsSize arithmeticInProof_7)

/-- Identify the upstream recursion with the one used in the nonvanishing proof. -/
theorem null_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) (j : ℕ) :
    null p K n k r τ γ U j = PrimeRecursion.null p K n k r τ γ U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [null,PrimeRecursion.null,ih]
    rfl

#print axioms null_eq
end
end Buchi.S11.Source06
