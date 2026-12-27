import SurvivorBound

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

def degreeCap : ℕ := 3002700430423764826139892154305384059

theorem component_bound [IsAlgClosed k] (hp : R₉ ^ 22 < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (he₂ : ∀ u ∈ (MvPolynomial.rename slotEquiv f).support,
      1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*P₉)
    (C : k[X][X]) (hf : Prime C)
    {S : Type} [CommRing S] (φ : PairSlots k 21 →+* S) (σ : S →+* S[X]) (s : Set S)
    (hφ : ∀ v, (σ (φ v)).natDegree ≤ (pairScale k 21 p v).natDegree)
    {E₀ : Type} [Field E₀] (atPoint : k[X][X] →+* E₀) (hc : atPoint C = 0)
    (U : k[X][X]) (hu : atPoint U ≠ 0)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i < 2^50*A₉)
    (h7 : ∀ i : Increments 21 →₀ ℕ, 2 * wt p i ≤ 6*S10.a*P₉ →
      φ (poweredPlane k p U *
        (pairShift k 21 p (MvPolynomial.rename slotEquiv f)).coeff i) ∈
        scaledSpan σ s (2^50*A₉*P₉))
    (surv : ∀ V : k[X][X],
      φ (poweredPlane k p V) ∈ scaledSpan σ s ((R₉^27+2^50*A₉)*P₉) →
      V ≠ 0 → (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^28) → C ∣ V) :
    C.natDegree ≤ degreeCap := by
  rcases Nat.eq_zero_or_pos C.natDegree with h|h
  · exact h.le.trans (Nat.zero_le _)
  have b := survivor_bound p hp f hn hd he he₂ (fun _ : Unit => C) (fun _ => h)
    (fun _ => hf) (fun i j _ => Subsingleton.elim i j) φ σ s hφ atPoint (fun _ => hc)
    U hu du h7 (fun _ => surv)
  simpa only [Fintype.sum_unique, degreeCap] using b

#print axioms component_bound
end
end Buchi.S10
