import TransferSum06
import TransferCoeff06
import TransferAAC06
import TransferOrders06
import TransferPair
import SurvivalBudget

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

set_option maxHeartbeats 600000 in
theorem transfer_row (z : WittVector p k) (hz : z.coeff 0 ≠ 0)
    (N : ℕ) (f : MvPolynomial XY k) (hf : ExpCardCondition (clearing p) f N)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (J : Pos →₀ ℕ) (hJ : Finsupp.weight (raw3 p) J ≤ λ₈*P₉)
    (hdeg : ∀ I : XY →₀ ℕ, ExpCardCondition (baseWeight p)
      ((transferPoly p (WittVector.map MvPolynomial.C z)
        (aevalIdentity p (depInProof 2 22) k) N I).coeff J) (Finsupp.weight (baseWeight p) I)) :
    oldEmbed k (dehom z (D p k J (homInput p N f))) ∈
      bounded (pairScale k 21 p) (rawFamily p (MvPolynomial.rename slotEquiv f) (λ₈*P₉))
        ((λ₈+2*A₉)*P₉) := by
  have hs := transfer_sum p z hz N f hf (transfer_clearing p N f hf)
  rw [transfer_coeff z N f _ hs J, map_sum]
  apply sum_mem
  intro I _
  let A := transferPoly p (WittVector.map MvPolynomial.C z)
    (aevalIdentity p (depInProof 2 22) k) N I
  change oldEmbed k (D p k I f * A.coeff J) ∈ _
  by_cases hA : A.coeff J = 0
  · rw [hA, mul_zero, map_zero]
    exact zero_mem _
  have hw := (transferPoly_order p (WittVector.map MvPolynomial.C z)
    (aevalIdentity p (depInProof 2 22) k) N I J (MvPolynomial.mem_support_iff.mpr hA)).trans hJ
  rw [mul_comm (D p k I f), map_mul, oldEmbed_D]
  apply AddSubmonoid.subset_closure
  refine ⟨_, ⟨I.mapDomain slotEquiv, (slot_weight p I).trans_le hw, rfl⟩, _, rfl, ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((oldEmbed_degree p _ (hdeg I)).trans hw)
    ((pair_degree k 21 p _ _ (raw_reindex p f hd) _).trans (Nat.sub_le _ _))

#print axioms transfer_row
end
end Buchi.S9
