import FlowRees
import InverseRestore
import RawCost

open Polynomial WittVector
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section
abbrev FormalAxes := Option (Option (Fin 5))

def axisPrice : FormalAxes → ℕ
  | none => 2
  | some none => 2
  | some (some _) => 1

variable (p : ℕ) [Fact p.Prime] {k R : Type} [Field k] [CommRing R]
local notation "W" => TruncatedWittVector p 22 R
local notation "L" => FormalAxes
local notation "E" => elimInr (fun _ : L => 22)
local notation "A" => idealMvPowerSeries k (fun _ : L => 22)
variable (φ : k →+* R) (z : FormalAxes → TruncatedWittVector p 22 R) (σ : R →+* R[X])

def specializeFlow (p : ℕ) (φ : k →+* R)
    (z : FormalAxes → TruncatedWittVector p 22 R) :
    MvPolynomial (elimInr (fun _ : FormalAxes => 22)) k →+* R :=
  MvPolynomial.eval₂Hom φ (fun v => (z v.1.1).coeff ⟨v.1.2,v.2⟩)

theorem specialize_axis (l : FormalAxes) :
    flowMap p (specializeFlow p φ z)
      (truncate 22 (aevalIdentity p (fun _ : L => 22) k l)) = z l := by
  apply TruncatedWittVector.ext
  intro j
  rw [flowMap_coeff,coeff_truncate,aevalIdentity,coeff_mk,dite_eq_left j.isLt,specializeFlow]
  erw [MvPolynomial.eval₂Hom_X']

theorem specialize_degree (hc : ∀ t, (σ (φ t)).natDegree ≤ 0)
    (hz : ∀ l, FlowDeg σ (2*axisPrice l) (z l)) (f : A) (d : ℕ)
    (hf : ∀ a ∈ f.support, slotMass p axisPrice a ≤ d) :
    (σ (specializeFlow p φ z f)).natDegree ≤ 2*d := by
  rw [f.as_sum,map_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hf a ha))
  rw [specializeFlow,MvPolynomial.eval₂Hom_monomial,map_mul]
  refine natDegree_mul_le.trans ?_
  rw [Nat.le_zero.mp (hc _),zero_add,slotMass,Finsupp.weight_apply,
    Finsupp.sum,Finsupp.prod,map_prod,Finset.mul_sum]
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
  intro v _
  rw [smul_eq_mul,mul_left_comm 2 (a v),← Nat.mul_assoc 2,map_pow]
  exact natDegree_pow_le_of_le _ (hz v.1.1 ⟨v.1.2,v.2⟩)

#print axioms specialize_degree
end
end Buchi.S7
