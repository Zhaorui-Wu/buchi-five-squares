import GenericLift
import OldSurvival
import OldPaid
import OldProject

open Polynomial
namespace Buchi.S9
noncomputable section
local notation "R₉" => BuchiS8.R
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
local notation "P₉" => p ^ 21

/- §8.4–§9: the input is now an unprojected, nonzero relation in the
two base variables. Neither B_old nor its multiplicity is an input. -/
set_option maxHeartbeats 800000 in
theorem lift_from_base (hp : R₉ ^ 22 < p)
    (f : MvPolynomial (Increments 21) k)
    (C : k[X][X]) (hl : 0 < C.natDegree) (hf : Prime C)
    (hdeg : ∀ β ∈ f.support, Finsupp.weight (rawWt p) β ≤ 2 * BuchiS8.A * P₉)
    (a lam : ℕ) (ha : reserve9 + 100 ≤ a) (hlam : lam + 3 ≤ a)
    (G : k[X][X]) (hG : G ≠ 0)
    (d : ℕ) (hd : d + 2 < R₉)
    (hraw : oldLift k G ∈ bounded (pairScale k 21 p) (rawFamily p f (lam*P₉)) (d*P₉))
    (U : k[X][X]) (hu : ¬ C ∣ U)
    (du : ∀ i ∈ U.support, (U.coeff i).natDegree + i ≤ R₉^27) (D : Set k[X][X])
    (clear : ∀ V : k[X][X], (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^27) →
      planeLift k p (curveStar P₉ V) ∈ bounded (pairScale k 21 p)
        (charged p f (3*a*P₉)) (R₉^27*P₉) → U*V ∈ D)
    (surv : ∀ V ∈ D, V ≠ 0 → (∀ i ∈ V.support, (V.coeff i).natDegree + i ≤ R₉^28) →
      C ∣ V) :
    ∃ (F : k[X][X]), groundPower p 21 F = C ∧ Prime F ∧ 0 < F.natDegree ∧
    (∀ i ∈ F.support, (F.coeff i).natDegree + i < R₉) ∧
    ∃ (E : Type) (_ : Field E) (r : (Slots k 21)[X] →+* E),
      (∀ b, r b = 0 ↔ F.map MvPolynomial.C ∣ b) ∧
      (∀ e : E, ∃ b c, r c ≠ 0 ∧ e = r b / r c) ∧
      ∃ y : Fin 21 → AlgebraicClosure E, ∀ i : Increments 21 →₀ ℕ,
        wt p i ≤ 3*(a-reserve9-100)*P₉ →
        MvPolynomial.eval₂Hom (algebraMap E (AlgebraicClosure E)) y (affineRows p f r i) = 0 := by
  obtain ⟨B,hb,db,hB⟩ := old_project p G hG hraw
  have hR : d+2 ≤ R₉^24 := hd.le.trans (Nat.le_self_pow (by decide) _)
  have hB' := bounded_weaken (Set.Subset.refl _) (Nat.mul_le_mul_right _ hR) hB
  have ho := old_paid p f lam _ (oldY_coeff k p)
  have hla : 3*(lam+2)*P₉ ≤ 3*a*P₉ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have df := old_survival p f hdeg a C B hb (fun i hi => (db i hi).trans_lt hd)
    hB' (fun g h => paid_mono p f hla (ho g h)) (cleared_survival p C hf f a U hu du D clear surv)
  have hD : 2*BuchiS8.A*P₉ ≤ 44*BuchiS8.A*P₉ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact surviving_lift p hp f C hl hf df (fun i hi => (hdeg i hi).trans hD)
    a lam ha hlam B hb (fun i hi => (db i hi).trans hd.le) hB' ho U hu du D clear surv

#print axioms lift_from_base
end
end Buchi.S9
