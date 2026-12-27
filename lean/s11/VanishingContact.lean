import VanishingInput
import ContactToNull

open Buchi.S7
namespace Buchi.S11
noncomputable section

local notation "R₉" => BuchiS8.R
local notation "D₁" => Buchi.S10.degreeCap
local notation "scaleJ" => (16 * (M₁ : ℝ))

variable {ι κ : Type}

/-- Integer protected by the single prime in all three steps. -/
def exclusion (labels : ι → ℤ) (x y t : ι) (v : ℕ → ι) (r : Fin 5 → ι) : ℤ :=
  labels x * labels y * labels t *
    (Matrix.of (fun i j : Fin (D₁+1) => labels (v (i.val+j.val)))).det * (∏ j, labels (r j))

variable [Fintype ι] [Fintype κ] (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pairs : Fin 10 → MvPolynomial ι ℤ)
    (x y t u : ι) (v w : ℕ → ι) (weights : ι → ℝ) (γ : ℕ → ℝ)
local notation "rowsP" => (paperRows pairs t x y (decide (labels x * labels y < 0)))

/- The prime and its coefficient field are internal to this contradiction.
The only external theorem needed is given by its exact type in PrimeBudget. -/
set_option maxHeartbeats 3000000 in
theorem contact_contradiction (hprime : Source06.PrimeBudget)
    (hρ : ∀ i, MvPolynomial.eval labels (ρ i) = 0)
    (hweights : ∀ i, weights i ≤ 4 * (M₁ : ℝ))
    (hpos : ∀ i, 0 ≤ weights i) (hx : weights x ≤ 2) (hy : weights y ≤ 2)
    (axis : 1 ≤ weights x ∨ 1 ≤ weights y)
    (shift : ℤ)
    (hT : MvPolynomial.X x - (shift : MvPolynomial ι ℤ) - MvPolynomial.X t ∈ Set.range ρ)
    (hV : ∀ j ≤ 2*D₁, MvPolynomial.X (v j) -
        (MvPolynomial.X u * MvPolynomial.X y ^ j + MvPolynomial.X t * MvPolynomial.X (w j))
        ∈ Set.range ρ)
    (r : Fin 5 → ι)
    (c : ℝ) (hc : 0 ≤ c)
    (wv : ∀ j ≤ 2*D₁, weights (v j) ≤ weights t-2*c)
    (hγ₂ : γ 1 = ((N₀ : ℝ)*(weights t-c)+4*(R₉:ℝ)^2) / scaleJ)
    (hγ₃ : γ 2 = (lastK*(weights x + weights y)-1) / scaleJ)
    (hsq : ∀ i, sqRelation x y r i ∈ Set.range ρ)
    (l d : Fin 10 → MarkData ι κ)
    (hpairs : ∀ j, pairs j = MvPolynomial.X (l j).g * MvPolynomial.X (d j).g)
    (hne : ∀ j, (l j).g ≠ (d j).g)
    (hdata : ∀ j, (l j).i ≠ (d j).i ∧ (l j).Valid ρ x y r ∧ (d j).Valid ρ x y r)
    (r₀ W h : ℝ) (hxw : weights x = 2*r₀)
    (hroot : ∀ j, r j ≠ x ∧ weights (r j) ≤ 1)
    (hw : 4 + r₀ - 12/h ≤ W) (hl : 12*(divisorOrder:ℝ)/h ≤ 1)
    (hγ₁ : γ 0 = ((divisorOrder:ℝ)*W - 1) / scaleJ)
    (J : ℝ) (data : PrimeInputs J labels ρ rowsP (paperPowers divisorOrder) weights γ
      (exclusion labels x y t v r)) :
    False := by
  obtain ⟨p,hp,hM,hk,hz⟩ := data.vanish hprime hρ hweights
  obtain ⟨z,hz₀,hne₀⟩ :=
    contact_nonzero (k := Source06.ResidueGeometry.PrimeFieldClosure p)
      p labels ρ pairs x y t u v w weights γ hk hρ hweights hpos hx hy axis shift hT hV
      r hM c hc wv hγ₂ hγ₃ hsq l d hpairs hne hdata r₀ W h hxw hroot hw hl hγ₁
  exact hne₀ (hz z hz₀)

#print axioms contact_contradiction
end
end Buchi.S11
