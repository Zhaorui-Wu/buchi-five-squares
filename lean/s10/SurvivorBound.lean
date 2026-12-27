import SumAxis
import AxisTransfer
import InputToLift

open scoped Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S9
namespace Buchi.S10
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

/- §10 degree sum, with the witnesses from §§6–7 and the survival criterion
as inputs; no eliminant, geometric point, or projection hypothesis. -/
set_option maxHeartbeats 1000000 in
theorem survivor_bound {J : Type} [Fintype J] [IsAlgClosed k] (hp : R₉ ^ 22 < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    (C : J → k[X][X]) (hl : ∀ j, 0 < (C j).natDegree) (hf : ∀ j, Prime (C j))
    (hs : ∀ i j, Associated (C i) (C j) → i = j)
    {S : Type} [CommRing S] (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀) (hc : ∀ j, atPoint (C j) = 0)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ s (2^50*A₉*P₉))
    (surv : ∀ j, ∀ V : k[X][X],
      φ (poweredPlane k p V) ∈ scaledSpan σ s ((R₉^27+2^50*A₉)*P₉) →
      V ≠ 0 → (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^28) → C j ∣ V) :
    ∑ j, (C j).natDegree ≤ 3002700430423764826139892154305384059 := by
  classical
  have hp' : R₉ < p := lt_of_le_of_lt (Nat.le_self_pow (by decide) R₉) hp
  have hd' : ExpCardCondition (baseWeight p) f (BuchiS8.gamma*P₉) := by
    intro i hi
    exact (hd i hi).trans (Nat.mul_le_mul_right _ (by decide +kernel : 2*A₉ ≤ BuchiS8.gamma))
  obtain ⟨G,hG,hmem⟩ := axis_transfer p hp' f hn hd'
  choose F hFC hF hpos dF hpt using fun j =>
    input_to_lift p hp f hn hd he (C j) (hl j) (hf j) φ σ s hφ atPoint (hc j)
      U hu du h7 (surv j)
  let e := Polynomial.mapEquiv (iterateFrobeniusEquiv k p 21)
  have deg (j) : (C j).natDegree = (F j).natDegree := by
    rw [← hFC j]
    change ((F j).map e.toRingHom).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom) e.injective]
  have sep (i j) (h : Associated (F i) (F j)) : i = j := by
    apply hs
    rw [← hFC i, ← hFC j]
    exact h.map (Polynomial.mapRingHom e.toRingHom)
  have dp (j) : (F j).natDegree < p :=
    lt_trans ((Nat.le_add_left _ _).trans_lt (dF j _
      (Polynomial.natDegree_mem_support_of_nonzero (hF j).ne_zero))) hp'
  let K := FractionRing (Slots k 21)
  let L := AlgebraicClosure K
  let ρ := (algebraMap K L).comp (algebraMap (Slots k 21) K)
  have hρ : Function.Injective ρ :=
    (algebraMap K L).injective.comp (IsFractionRing.injective (Slots k 21) K)
  simp_rw [deg]
  exact sum_from_axis p ρ hρ _ (raw_reindex p f hd) he₂ G hG hmem F hF hpos dp sep hpt

#print axioms survivor_bound
end
end Buchi.S10
