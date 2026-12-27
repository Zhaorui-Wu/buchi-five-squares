import WittLocal
import SlotBound

open MvPolynomial
namespace Buchi.S10
noncomputable section
variable (p : ℕ) [Fact p.Prime] {L : Type} [Field L]

/-- Inverse Witt translation preserves the global weight budget on every coordinate. -/
theorem shiftLocal_symm_bound (v : Fin 22 → L) (i : Fin 22) :
    (shiftLocal p v).symm (X i) ∈ globalB L (bWt p) (bWt p i) := by
  rw [shiftLocal_symm_X]
  apply shift_slot_bound
  · intro j _
    rw [WittVector.map_coeff, global_mem_iff]
    intro u hu
    exact ((global_mem_iff ..).mp (global_const _ _) u hu).trans (Nat.zero_le _)
  · intro j hj
    have hj' : j < 22 := lt_of_le_of_lt hj i.isLt
    rw [localVars,WittVector.coeff_mk,dite_eq_left hj',global_mem_iff]
    intro u hu
    rw [support_X,Finset.mem_singleton] at hu
    simp [hu,Finsupp.weight_single,bWt]

#print axioms shiftLocal_symm_bound
end
end Buchi.S10
