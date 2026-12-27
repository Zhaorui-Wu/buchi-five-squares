import VanishingRules
import Labelled

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial
namespace Buchi.S11
noncomputable section
open Source06

variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "scaleJ" => (16 * (M₁ : ℝ))
local notation "Q₀" => Numeric.F primeK
local notation "Kₚ" p => ResidueGeometry.PrimeFieldClosure p

/-- The prime-independent size conditions not already required by §7.
The equations vanish and weights are bounded separately in contact_nonzero. -/
structure PrimeInputs (J : ℝ) (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (rows : ℕ → Fin 10 → MvPolynomial ι ℤ) (powers : ℕ → Fin 10 → ℕ)
    (weights : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) : Prop where
  card_vars : Fintype.card ι ≤ Numeric.a
  card_eqs : Fintype.card κ ≤ Numeric.a
  budget : (Q₀ : ℝ) ≤ J
  label_height : ∀ i, intLogHeight (labels i) ≤ weights i / scaleJ * J
  equations : ∀ i, CharZeroCondition primeK Q₀ J (ρ i)
  tests : ∀ j < 3,
    (∀ f, CharZeroCondition primeK Q₀ J (rows j f) ∧ powers j f ≤ primeK ∧
      0 < eval labels (rows j f) ∧ intLogHeight (eval labels (rows j f)) ≤ J / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval labels (rows j f)) (eval labels (rows j f'))) ∧
    0 ≤ γ j ∧ γ j + 1 / (primeK : ℝ) ≤
      ∑ f, powers j f * (intLogHeight (eval labels (rows j f)) / J)
  exclusion_ne : M ≠ 0
  exclusion_height : intLogHeight M ≤ primeK * J

theorem specialize_prime (h : PrimeBudget) (hv : Fintype.card ι ≤ Numeric.a)
    (he : Fintype.card κ ≤ Numeric.a) :
    IntegerPrimeVanishingCriterion ι κ (Fin 10) 22 3 primeK Q₀ Q₀ := by
  have ha : Numeric.a ≤ primeK := (show Numeric.a ≤ BuchiS8.R^100 by decide +kernel).trans
    (Nat.le_mul_of_pos_right _ invC_pos)
  have hn : 22 ≤ primeK := (show 22 ≤ Numeric.a by decide +kernel).trans ha
  have hs := h ι κ (Fin 10) Numeric.n 3 Numeric.a primeK hv he
    (by rw [Fintype.card_fin]; decide +kernel) (by decide +kernel) ha
    (by decide) hn ((show 3 ≤ 22 by decide).trans hn)
  rw [specialize] at hs
  exact hs

/-- One prime is chosen for all three stages. The output invokes the
same labels, equations, rows and evaluation as the nonvanishing theorem. -/
theorem PrimeInputs.vanish {J : ℝ} {labels : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {rows : ℕ → Fin 10 → MvPolynomial ι ℤ} {powers : ℕ → Fin 10 → ℕ}
    {weights : ι → ℝ} {γ : ℕ → ℝ} {M : ℤ}
    (data : PrimeInputs J labels ρ rows powers weights γ M)
    (h : PrimeBudget) (hρ : ∀ i, eval labels (ρ i) = 0)
    (hweights : ∀ i, weights i ≤ 4 * (M₁ : ℝ)) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ primeK < p ∧
      ∀ F ∈ PrimeRecursion.null p (Kₚ p) 22 primeK (labelledEquations p (Kₚ p) ρ)
        (fun i => weights i / scaleJ) γ (labelledRows p (Kₚ p) rows powers) 3,
        ev (Kₚ p) (fun _ : ι => 22) (wittVector_2 p (Kₚ p) labels) F = 0 := by
  have hscale : 0 < scaleJ := by
    have hm : 0 < M₁ := by decide +kernel
    positivity
  have hw (i : ι) : weights i / scaleJ ≤ 1 / 4 := by
    apply (div_le_iff₀ hscale).mpr
    linarith only [hweights i]
  obtain ⟨p,hp,hM,hk,hz⟩ := specialize_prime h data.card_vars data.card_eqs J
    labels ρ rows powers (fun i => weights i / scaleJ) γ M data.budget
    (fun i => ⟨data.label_height i,hw i⟩) (fun i => ⟨data.equations i,hρ i⟩)
    data.tests data.exclusion_ne data.exclusion_height
  rw [null_eq] at hz
  exact ⟨p,hp,hM,hk,hz⟩

#print axioms PrimeInputs.vanish
end
end Buchi.S11
