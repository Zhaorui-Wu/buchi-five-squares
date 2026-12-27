import TransferRow
import TransferDegree06
import RestoreMultiplicity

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

set_option maxHeartbeats 800000 in
theorem input_to_base [IsAlgClosed k] (hp : R₉ < p)
    (f : MvPolynomial XY k) (hn : f ≠ 0)
    (hd : ExpCardCondition (baseWeight p) f (2*A₉*P₉))
    (he : ExpCardCondition (energy p) f (43*A₉*P₉/27)) :
    ∃ G : k[X][X], G ≠ 0 ∧ oldLift k G ∈ bounded (pairScale k 21 p)
      (rawFamily p (MvPolynomial.rename slotEquiv f) (λ₈*P₉)) ((κ₈+(λ₈+2*A₉))*P₉) := by
  obtain ⟨G,δ,L,z,hz,_,_,_,_,hne,hs,_,hG,ht⟩ := input_eliminate42 p hp f hn hd he
  obtain ⟨g,hg,hg'⟩ := oldEmbed_base (dehom z G) hne hs
  refine ⟨g,hg,?_⟩
  rw [hg',hG,map_list_sum,List.map_map]
  apply list_sum_mem
  intro y hy
  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hy
  obtain ⟨hJ,_,_,hA,_⟩ := ht t ht'
  have hrow := transfer_row p z hz _ f (clearing_bound p f hd he) hd t.I hJ
    (fun I => transferPoly_degree p z _ I t.I)
  rw [Function.comp_apply,map_mul,mul_comm _ (oldEmbed k (dehom z t.A)),
    Nat.add_mul κ₈]
  exact bounded_mul_left (oldEmbed_degree p _ hA) hrow

#print axioms input_to_base
end
end Buchi.S9
