import FirstNullScale

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial Buchi.S11 Buchi.S9
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι κ : Type}
    (ρ : κ → MvPolynomial ι ℤ)
local notation "S" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "P" => p ^ 21
local notation "σ" => actualScale K ι p 21
local notation "A₇" => BuchiS8.A
local notation "J₀" => (16 * (M₁ : ℝ))

/-- Input from the polynomial in independent error coordinates for a
pair. Only the equations actually used by F have to be quadratic. -/
def PairContact (f : S) (l r : ι) (c : ℕ) : Prop :=
  ∃ (F : MvPolynomial E S) (sl sr : κ → Bool),
    restoreErrors p K ρ F = f ∧
    (slotScale σ (fun v : E => p^v.1.2) F).natDegree ≤ 20*A₇*P ∧
    (∀ v ∈ F.vars, (ρ v.1.1).totalDegree ≤ 2) ∧
    C (baseSlot K l ^ c) ∣ scaleErrors p sl (baseSlot K l ^ 24) F ∧
    C (baseSlot K r ^ c) ∣ scaleErrors p sr (baseSlot K r ^ 24) F

theorem pair_to_expansion (f : S) (l r : ι) (b c : ℕ) (hlr : l ≠ r)
    (hbc : (b+24)*P ≤ c) (h : PairContact p K ρ f l r c) :
    (σ f).natDegree ≤ 40*A₇*P ∧
    FirstExpansion p K ρ f ((baseSlot K l * baseSlot K r)^(b*P)) := by
  obtain ⟨F,sl,sr,rfl,hd,hq,hl,hr⟩ := h
  exact ⟨restore_first_degree p K ρ F hd hq,
    restore_first p K ρ F _ hd hq (fun a _ => unscale_pair p l r hlr sl sr F b c hbc hl hr a)⟩

/-- Contact in the two separately rescaled discrepancy systems suffices
at each of the ten positions. The actual first null test follows without
postulating a representation, a multiplier bound, or a restored degree. -/
theorem paper_first_of_scaled (labels : ι → ℤ) (pairs : Fin 10 → MvPolynomial ι ℤ)
    (t x y : ι) (b c : ℕ) (l r : Fin 10 → ι)
    (hp : ∀ j, pairs j = X (l j) * X (r j)) (hlr : ∀ j, l j ≠ r j)
    (hbc : (b+24)*P ≤ c) (w : ι → ℝ) (γ : ℕ → ℝ) (cap : ℝ) (f : S)
    (hc : actualCost p K 22 w f ≤ cap) (hγ : cap / J₀ ≤ γ 0)
    (h : ∀ j, PairContact p K ρ f (l j) (r j) c) :
    f ∈ PrimeRecursion.null p K 22 primeK (labelledEquations p K ρ)
      (fun i => w i / J₀) γ (labelledRows p K
        (paperRows pairs t x y (decide (labels x * labels y < 0))) (paperPowers b)) 1 := by
  have aux (j) := pair_to_expansion p K ρ f (l j) (r j) b c (hlr j) hbc (h j)
  exact paper_first_null p K ρ labels pairs t x y b l r hp w γ cap f
    ((aux 0).1.trans (Nat.mul_le_mul_right _ first_budget)) hc hγ (fun j => (aux j).2)

#print axioms pair_to_expansion
#print axioms paper_first_of_scaled
end
end Buchi.S7
