import EnterNull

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

/- Last two submodule transitions starting with the §7 relations. -/
set_option maxHeartbeats 1800000 in
theorem input_to_null [IsAlgClosed k] (hprime : primeK < p)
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
    {J : Type} (N A D W₂ W₃ : Submodule k S) (U₂ U₃ : J → S)
    (hs : ∀ z ∈ s, z ∈ A ⊔ N)
    (hA : ∀ z ∈ A, b z = 0)
    (hD : ∀ z, (σ z).natDegree ≤ primeK*P₉ → z ∈ D)
    (hW₂ : ∀ z, w z ≤ (N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2 → z ∈ W₂)
    (hW₃ : ∀ z, w z ≤ lastK*(w (φ (poweredPlane k p (C X))) +
      w (φ (poweredPlane k p X)))-1 → z ∈ W₃)
    (hU₂ : ∀ j, U₂ j = 1 ∨ U₂ j = T^g₀ ∨ U₂ j = -(T^g₀))
    (hU₃ : let M := (φ (poweredPlane k p (C X)) * φ (poweredPlane k p X))^lastK
           ∀ j, U₃ j = 1 ∨ U₃ j = M ∨ U₃ j = -M) :
    ∃ z ∈ advance (advance N A D W₂ U₂) A D W₃ U₃, b z ≠ 0 := by
  have hh : halfK ≤ primeK := Nat.div_le_self _ _
  exact enter_null σ s b T (φ (poweredPlane k p (C X))) (φ (poweredPlane k p X))
    g₀ halfK lastK primeK P₉ w ((N₀ : ℝ)*(wT-c)+4*(R₉:ℝ)^2)
    N A D W₂ W₃ U₂ U₃ hh hs hA hD hW₂ hW₃ hU₂ hU₃
    (depth_three p hprime f hn hd he he₂ φ σ s hφ atPoint U hu du h7
      b i hi U' T V W hι dV dW dU dT hV hT hdet w hw wT c hc wx wy wv ev hcst bx by' axis)

#print axioms input_to_null
end
end Buchi.S11
