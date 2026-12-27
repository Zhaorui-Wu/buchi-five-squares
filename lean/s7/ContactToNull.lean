import SevenOne
import ContactActual

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
open Buchi.S10
open Buchi.S11 Buchi.S6 Buchi.S6.Lattice
namespace Buchi.S7
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

local notation "D₁" => Buchi.S10.degreeCap



open PrimeRecursion
variable {ι κ : Type} (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pairs : Fin 10 → MvPolynomial ι ℤ)
    (x y t u : ι) (v w : ℕ → ι) (weights : ι → ℝ) (γ : ℕ → ℝ)
local notation "b₀" => (AlgHom.toRingHom (ev k (fun _ : ι => 22) (wittVector_2 p k labels)))
local notation "scaleJ" => (16 * (M₁ : ℝ))
local notation "rowsP" => (paperRows pairs t x y (decide (labels x * labels y < 0)))
local notation "UH" => (labelledRows p k rowsP (paperPowers divisorOrder))
local notation "nr" => (labelledEquations p k ρ)
local notation "mNull" => (PrimeRecursion.null p k 22 primeK nr (fun i => weights i / scaleJ) γ UH)


/- The arithmetic input suffices. The two rank estimates, signed lattice
mean and tail estimate used in §6 are now internal to contact_actual. -/
set_option maxHeartbeats 3000000 in
theorem contact_nonzero [IsAlgClosed k] (hprime : primeK < p)
    (hρ : ∀ i, MvPolynomial.eval labels (ρ i) = 0)
    (hweights : ∀ i, weights i ≤ 4 * (M₁ : ℝ))
    (hpos : ∀ i, 0 ≤ weights i) (hx : weights x ≤ 2) (hy : weights y ≤ 2)
    (axis : 1 ≤ weights x ∨ 1 ≤ weights y)
    (shift : ℤ)
    (hT : MvPolynomial.X x - (shift : MvPolynomial ι ℤ) - MvPolynomial.X t ∈ Set.range ρ)
    (hV : ∀ j ≤ 2*D₁, MvPolynomial.X (v j) -
        (MvPolynomial.X u * MvPolynomial.X y ^ j + MvPolynomial.X t * MvPolynomial.X (w j))
        ∈ Set.range ρ)
    (r : Fin 5 → ι) (hgood : ¬ (p:ℤ) ∣ labels x * labels y * labels t *
      (Matrix.of (fun r j : Fin (D₁+1) => labels (v (r.val+j.val)))).det * (∏ j, labels (r j)))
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
    (hγ₁ : γ 0 = ((divisorOrder:ℝ)*W - 1) / scaleJ) :
    ∃ z ∈ mNull 3, b₀ z ≠ 0 := by
  have hp : 21 < p := lt_trans (lt_of_lt_of_le
    (show 21 < R₉^100 by decide +kernel) (Nat.le_mul_of_pos_right _ invC_pos)) hprime
  have h4 : 4 < p := lt_trans (by decide : 4 < 21) hp
  obtain ⟨f,hn,hd,he,he₂,hL,hS⟩ := contact_actual k p h4
  have hr : ¬ (p:ℤ) ∣ ∏ j, labels (r j) := fun h =>
    hgood (dvd_mul_of_dvd_right h _)
  have hu := clearing_nonzero k p x y r ρ labels hρ hsq hr (180*S10.a)
  have du := clearing_degree k (180*S10.a) (by decide +kernel)
  exact paper_nonzero p labels ρ pairs divisorOrder x y t u v w weights γ hprime hρ hweights
    hpos hx hy axis shift hT hV (∏ j, labels (r j)) hgood c hc wv hγ₂ hγ₃ f hn hd he he₂
    (clearingPlane k (180*S10.a)) hu du
    (seven_one p labels ρ pairs x y t weights γ hp hpos hx hy r hsq l d hpairs hne hdata
      r₀ W h hxw hroot hw hl hγ₁ f hd (hL 0) hS)

#print axioms contact_nonzero
end
end Buchi.S7
