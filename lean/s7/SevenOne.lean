import FlowToSeven
import DivisorOrder
import RawBudget
import InverseLow
import SolvedMass

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
open Buchi.S10
open Buchi.S11 Buchi.S6
namespace Buchi.S7
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

local notation "D₁" => Buchi.S10.degreeCap



open PrimeRecursion
variable {ι κ : Type} (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pairs : Fin 10 → MvPolynomial ι ℤ)
    (x y t u : ι) (v w : ℕ → ι) (weights : ι → ℝ) (γ : ℕ → ℝ)
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "φ₀" => (labelMap k x y)
local notation "b₀" => (AlgHom.toRingHom (ev k (fun _ : ι => 22) (wittVector_2 p k labels)))
local notation "point" => (RingHom.comp b₀ (RingHom.comp φ₀ (poweredPlane k p)))
local notation "scaleJ" => (16 * (M₁ : ℝ))
local notation "rowsP" => (paperRows pairs t x y (decide (labels x * labels y < 0)))
local notation "UH" => (labelledRows p k rowsP (paperPowers divisorOrder))
local notation "nr" => (labelledEquations p k ρ)
local notation "mNull" => (PrimeRecursion.null p k 22 primeK nr (fun i => weights i / scaleJ) γ UH)
local notation "sp" => (SetLike.coe (PrimeRecursion.submoduleInProof_15 p k 22 primeK nr ⊔ mNull 1))


set_option maxHeartbeats 3000000 in
/-- Equation (7.1). Of the five low tests only the one for T is needed here.
The clearing polynomial is fixed independently of I and of f. -/
theorem seven_one (hp : 21 < p)
    (hpos : ∀ i, 0 ≤ weights i) (hx : weights x ≤ 2) (hy : weights y ≤ 2)
    (r : Fin 5 → ι)
    (hsq : ∀ i, sqRelation x y r i ∈ Set.range ρ)
    (l d : Fin 10 → MarkData ι κ)
    (hpairs : ∀ j, pairs j = MvPolynomial.X (l j).g * MvPolynomial.X (d j).g)
    (hne : ∀ j, (l j).g ≠ (d j).g)
    (hdata : ∀ j, (l j).i ≠ (d j).i ∧ (l j).Valid ρ x y r ∧ (d j).Valid ρ x y r)
    (r₀ W h : ℝ) (hxw : weights x = 2*r₀)
    (hroot : ∀ j, r j ≠ x ∧ weights (r j) ≤ 1)
    (hw : 4 + r₀ - 12/h ≤ W) (hl : 12*(divisorOrder:ℝ)/h ≤ 1)
    (hγ₁ : γ 0 = ((divisorOrder:ℝ)*W - 1) / scaleJ)
    (f : MvPolynomial XY k) (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (hL : lowTest k p 0 f = 0) (hS : ∀ i, squareTest k p i f = 0)
    (i : Index) (hi : 2*wt p i ≤ 6*S10.a*P₉) :
    labelMap k x y (poweredPlane k p (clearingPlane k (180*S10.a)) *
      (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan (actualScale k ι p 21) sp (2^50*A₉*P₉) := by
  classical
  let δ : ι → ℕ := fun j => if j = x then 1 else 0
  let q : ι → ℕ := fun j => ⌈weights j + 2*(1-r₀)*(δ j:ℝ)⌉₊
  have ht (j) : weights j + 2*(1-r₀)*(δ j:ℝ) ≤ q j := Nat.le_ceil _
  have qx : q x ≤ 2 := by
    apply Nat.ceil_le.mpr
    simp [δ,hxw]
    linarith
  have qy : q y ≤ 2 := by
    by_cases hxy : y = x
    · exact hxy.symm ▸ qx
    apply Nat.ceil_le.mpr
    simpa [δ,hxy] using hy
  have qr (j) : q (r j) ≤ 1 := by
    apply Nat.ceil_le.mpr
    simpa [δ,(hroot j).1] using (hroot j).2

  refine flow_to_seven p k x y r ρ (mNull 1) hsq _ (labelPhi_forward p k x y r hp) f hd ?_ i hi
  intro i hi
  refine paper_first_of_scaled p k ρ labels pairs t x y divisorOrder (squareOrder p)
    (fun j => (l j).g) (fun j => (d j).g) hpairs hne (divisor_cut p) weights γ _ _ le_rfl ?_ ?_
  · rw [hγ₁]
    have hr₀ : 0 ≤ r₀ := by linarith only [hpos x,hxw]
    have hr : r₀ ≤ 1 := by linarith only [hx,hxw]
    apply div_le_div_of_nonneg_right _ (by unfold M₁; positivity)
    apply raw_cap p q δ weights r₀ W h hr₀ hr hw hl ht
    intro z hz
    exact ⟨flowRow_upper p k hp x y r q qx qy qr f hd i hi z hz,
      flowRow_mass p k x y r δ (by simp [δ]) hL i z hz⟩
  · intro j
    obtain ⟨hij,hlj,hdj⟩ := hdata j
    exact pair_contact p k ρ r (l j) (d j) hp hij hlj hdj f i
      (fun m => (squareTest_zero k p m f).mp (hS m))
      (solved_cap p k r (l j) (d j) hp hij f hd i hi)

#print axioms seven_one
end
end Buchi.S7
