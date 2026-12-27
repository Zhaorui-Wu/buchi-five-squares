import InputToBase
import BaseToLift
import Constants
import ApplySeven

open scoped Polynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S9
noncomputable section

local notation "A₉" => BuchiS8.A
local notation "R₉" => BuchiS8.R
local notation "κ₈" => BuchiS8.kappa
local notation "λ₈" => BuchiS8.cost
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "P₉" => p ^ 21

/- The generic §9 lift starting with the actual §6 input bounds.
No elimination data or old polynomial is assumed. -/
set_option maxHeartbeats 800000 in
theorem input_to_lift [IsAlgClosed k] (hp : R₉ ^ 22 < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27))
    (C : k[X][X]) (hl : 0 < C.natDegree) (hf : Prime C)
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
    ∃ (F : k[X][X]), groundPower p 21 F = C ∧ Prime F ∧ 0 < F.natDegree ∧
    (∀ i ∈ F.support, (F.coeff i).natDegree + i < R₉) ∧
    ∃ (E : Type) (_ : Field E) (r : (Slots k 21)[X] →+* E),
      (∀ b, r b = 0 ↔ F.map MvPolynomial.C ∣ b) ∧
      (∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c) ∧
      ∃ y : Fin 21 → AlgebraicClosure E, ∀ i : Increments 21 →₀ ℕ,
        wt p i ≤ 3*(S10.a-reserve9-100)*P₉ →
        MvPolynomial.eval₂Hom (algebraMap E (AlgebraicClosure E)) y (affineRows p (MvPolynomial.rename slotEquiv f) r i) = 0 := by
  have hp' : R₉ < p := lt_of_le_of_lt (Nat.le_self_pow (by decide) R₉) hp
  obtain ⟨G,hG,hraw⟩ := input_to_base p hp' f hn hd he
  have hcu : ¬ C ∣ U := by
    rintro ⟨T,rfl⟩
    exact hu (by rw [map_mul,hc,zero_mul])
  have hdU : 2^50*A₉ ≤ R₉^27 := by decide +kernel
  let D := {V : k[X][X] | φ (poweredPlane k p V) ∈ scaledSpan σ s ((R₉^27+2^50*A₉)*P₉)}
  refine lift_from_base p hp _ C hl hf (raw_reindex p f hd) S10.a λ₈ (by decide +kernel)
    (by decide +kernel) G hG (κ₈+(λ₈+2*A₉)) (by decide +kernel) hraw
    U hcu (fun i hi => (du i hi).le.trans hdU) D ?_ surv
  intro V _ hV
  refine apply_seven p φ σ s hφ U _ ?_ V hV
  rintro _ ⟨i,hi,rfl⟩
  apply h7
  exact (Nat.mul_le_mul_left 2 hi).trans (by rw [← Nat.mul_assoc,← Nat.mul_assoc])

#print axioms input_to_lift
end
end Buchi.S9
