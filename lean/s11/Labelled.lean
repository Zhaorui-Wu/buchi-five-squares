import InputToNull
import ActualCost
import ActualDegree
import PrimeRecursion
import Discrepancy
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

open Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
open Buchi.S10
namespace Buchi.S11
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

local notation "D₁" => Buchi.S10.degreeCap


open PrimeRecursion
variable {ι κ J : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "σ₀" => (actualScale k ι p 21)
local notation "scaleJ" => (16 * (M₁ : ℝ))

def labelledRows (k : Type) [Field k] [CharP k p]
    (u : ℕ → J → MvPolynomial ι ℤ) (g : ℕ → J → ℕ) (j : ℕ) (a : J) :
    idealMvPowerSeries k (fun _ : ι => 22) :=
  grpOver p (fun _ : ι => 22) k (MvPolynomial.map (Int.castRingHom k) (u j a)) ^ g j a

def labelledEquations (k : Type) [Field k] [CharP k p]
    (ρ : κ → MvPolynomial ι ℤ) (i : κ) : WittVector p (idealMvPowerSeries k (fun _ : ι => 22)) :=
  MvPolynomial.aeval (aevalIdentity p (fun _ : ι => 22) k) (ρ i)

variable (labels : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → J → MvPolynomial ι ℤ) (g : ℕ → J → ℕ)
    (weights : ι → ℝ) (γ : ℕ → ℝ)
local notation "w₀" => (actualCost p k 22 weights)
local notation "b₀" => (AlgHom.toRingHom (ev k (fun _ : ι => 22) (wittVector_2 p k labels)))
local notation "r₀" => (labelledEquations p k ρ)
local notation "τ₀" => (fun i => weights i / scaleJ)
local notation "U₀" => (labelledRows p k u g)
local notation "N₁" => (PrimeRecursion.null p k 22 primeK r₀ τ₀ γ U₀ 1)
local notation "Δ₀" => (submoduleInProof_15 p k 22 primeK r₀)

/- All three stages refer to one system of integer labels, one prime, and
one set of divisor polynomials.  The degree and charge tests, discrepancy
vanishing, and the step equations are proved, not parameters. -/
set_option maxHeartbeats 2400000 in
theorem labelled_nonzero [IsAlgClosed k] (hprime : primeK < p)
    (hρ : ∀ i, MvPolynomial.eval labels (ρ i) = 0)
    (hweights : ∀ i, weights i ≤ 4 * (M₁ : ℝ))
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    (φ : PairSlots k 21 →+* 𝒮) (s : Set 𝒮)
    (hφ : ∀ v, (σ₀ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ₀ s (2^50*A₉*P₉))
    (i : k) (hi : atPoint (C (X - C i)) ≠ 0)
    (U' T : 𝒮) (V W : ℕ → 𝒮)
    (hι : ∀ t : k, φ (poweredPlane k p (C (C t))) = algebraMap k 𝒮 t)
    (dV : ∀ j ≤ 2*D₁, (σ₀ (V j)).natDegree ≤ P₉)
    (dW : ∀ j ≤ 2*D₁, (σ₀ (W j)).natDegree ≤ P₉)
    (dU : (σ₀ U').natDegree ≤ P₉) (dT : (σ₀ T).natDegree ≤ P₉)
    (hV : ∀ j ≤ 2*D₁, V j - (U' * φ (poweredPlane k p X)^j + T * W j) ∈ scaledSpan σ₀ s 0)
    (hT : φ (poweredPlane k p (C (X - C i))) - T ∈ scaledSpan σ₀ s 0)
    (hdet : (Matrix.of (fun r j : Fin (D₁+1) => b₀ (V (r.val+j.val)))).det ≠ 0)
    (wT c : ℝ) (hc : 0 ≤ c)
    (wx : w₀ (φ (poweredPlane k p (C X))) ≤ 2) (wy : w₀ (φ (poweredPlane k p X)) ≤ 2)
    (wv : ∀ j ≤ 2*D₁, w₀ (V j) ≤ wT-2*c)
    (hev : ∀ G, atPoint G ≠ 0 → b₀ (φ (poweredPlane k p G)) ≠ 0)
    (bx : b₀ (φ (poweredPlane k p (C X))) ≠ 0) (by' : b₀ (φ (poweredPlane k p X)) ≠ 0)
    (axis : 1 ≤ w₀ (φ (poweredPlane k p (C X))) ∨ 1 ≤ w₀ (φ (poweredPlane k p X)))
    (hs : ∀ z ∈ s, z ∈ Δ₀ ⊔ N₁)
    (hγ₂ : γ 1 = ((N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2) / scaleJ)
    (hγ₃ : γ 2 = (lastK*(w₀ (φ (poweredPlane k p (C X))) +
      w₀ (φ (poweredPlane k p X)))-1) / scaleJ)
    (hU₂ : ∀ j, U₀ 1 j = 1 ∨ U₀ 1 j = T^g₀ ∨ U₀ 1 j = -(T^g₀))
    (hU₃ : let M := (φ (poweredPlane k p (C X)) * φ (poweredPlane k p X))^lastK
           ∀ j, U₀ 2 j = 1 ∨ U₀ 2 j = M ∨ U₀ 2 j = -M) :
    ∃ z ∈ PrimeRecursion.null p k 22 primeK r₀ τ₀ γ U₀ 3, b₀ z ≠ 0 := by
  have hJ : 0 < scaleJ := by unfold M₁; positivity
  rw [null_step _ _ _ _ _ _ _ _ 2, null_step _ _ _ _ _ _ _ _ 1]
  refine input_to_null p hprime f hn hd he he₂ φ σ₀ s hφ atPoint U hu du h7
    b₀ i hi U' T V W hι dV dW dU dT hV hT hdet w₀ (actualCost_bound p k 22 weights)
    wT c hc wx wy wv hev ?_ bx by' axis N₁ Δ₀ _ _ _ (U₀ 1) (U₀ 2) hs
    (discrepancy_vanish p k 22 primeK labels ρ hρ) ?_ ?_ ?_ hU₂ hU₃
  · exact fun n z hz => actualCost_le (by positivity) hweights n (actual_degree p 21 z n hz)
  · exact fun z hz => actual_degree p 21 z primeK hz
  · intro z hz
    rw [hγ₂]
    exact actualCost_mem_div scaleJ hJ hz
  · intro z hz
    rw [hγ₃]
    exact actualCost_mem_div scaleJ hJ hz

#print axioms labelled_nonzero
end
end Buchi.S11
