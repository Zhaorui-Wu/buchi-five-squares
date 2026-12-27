import Localization
import EitherAxis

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

/- From a first contact and the moment data to the last test.
No hypothesis on survivors, their degrees, the eliminant or its gcd. -/
set_option maxHeartbeats 1800000 in
theorem input_to_last [IsAlgClosed k] (hprime : primeK < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    {S : Type} [CommRing S] [Algebra k S] (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ s (2^50*A₉*P₉))
    {L : Type} [Field L] (b : S →+* L) (i : k) (hi : atPoint (C (X - C i)) ≠ 0)
    (U' T : S) (V W : ℕ → S)
    (hι : ∀ t : k, φ (poweredPlane k p (C (C t))) = algebraMap k S t)
    (dV : ∀ j ≤ 2*D₁, (σ (V j)).natDegree ≤ P₉)
    (dW : ∀ j ≤ 2*D₁, (σ (W j)).natDegree ≤ P₉)
    (dU : (σ U').natDegree ≤ P₉) (dT : (σ T).natDegree ≤ P₉)
    (hV : ∀ j ≤ 2*D₁, V j - (U' * φ (poweredPlane k p X)^j + T * W j) ∈ scaledSpan σ s 0)
    (hT : φ (poweredPlane k p (C (X - C i))) - T ∈ scaledSpan σ s 0)
    (hdet : (Matrix.of (fun r j : Fin (D₁+1) => b (V (r.val+j.val)))).det ≠ 0)
    (w : S → ℝ) (hw : CostBound k w) (wT c : ℝ) (hc : 0 ≤ c)
    (wx : w (φ (poweredPlane k p (C X))) ≤ 2) (wy : w (φ (poweredPlane k p X)) ≤ 2)
    (wv : ∀ j ≤ 2*D₁, w (V j) ≤ wT-2*c)
    (ev : ∀ G, atPoint G ≠ 0 → b (φ (poweredPlane k p G)) ≠ 0)
    (hcst : ∀ (n : ℕ) (z : S), (σ z).natDegree ≤ n*P₉ → w z ≤ 4*(M₁:ℝ)*n)
    (bx : b (φ (poweredPlane k p (C X))) ≠ 0) (by' : b (φ (poweredPlane k p X)) ≠ 0)
    (axis : 1 ≤ w (φ (poweredPlane k p (C X))) ∨ 1 ≤ w (φ (poweredPlane k p X)))
    (hv : ∀ z ∈ stepTwo σ s T g₀ halfK P₉ w ((N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2), b z = 0) :
    let t := stepTwo σ s T g₀ halfK P₉ w ((N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2)
    ∃ z ∈ last σ t (φ (poweredPlane k p (C X))) (φ (poweredPlane k p X)) lastK primeK P₉ w,
      b z ≠ 0 := by
  intro t
  have hp : R₉^22 < p := lt_of_le_of_lt ((show R₉^22 ≤ R₉^100 by decide +kernel).trans
    (Nat.le_mul_of_pos_right _ invC_pos)) hprime
  let ι := φ.comp (poweredPlane k p)
  obtain ⟨B,hB,dB,hspan⟩ := initial_relation p hp f hn hd he φ σ s hφ atPoint U hu du h7
  have loc := (localization p hp f hn hd he he₂ φ σ s hφ atPoint U hu du h7
    b i hi U' T V W hι dV dW dU dT hV hT hdet w hw wT c hc wx wy wv).2
  have dX : (σ (ι (C X))).natDegree ≤ P₉ := by
    change (σ (φ (poweredPlane k p (C X)))).natDegree ≤ p^21
    simpa only [one_mul] using powered_degree_le p φ σ hφ (C X) 1 (by simp)
  have hσ (u : k) : (σ (algebraMap k S u)).natDegree ≤ 0 := by
    rw [← hι]
    exact powered_C_degree p φ σ hφ u
  have sub : s ⊆ t := fun _ h => Or.inl h
  exact either_axis ι σ b atPoint t P₉ (powered_degree_le p φ σ hφ) ev
    B hB dB (scaled_subset sub hspan) loc w hι hσ hw hcst bx by' dX
    (powered_X_degree p φ σ hφ) hv axis

#print axioms input_to_last
end
end Buchi.S11
