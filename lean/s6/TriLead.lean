import TriSlot

open WittVector Polynomial Buchi.S7
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "δ" => triScale k p

theorem tri_plane : FlowDeg δ 0 (truncate 22 (planeWitt k p 0)) := by
  intro j
  rw [coeff_truncate,planeWitt,aevalIdentity,coeff_mk,dite_eq_left j.isLt]
  erw [triScale_X]
  simp [triWeight]

theorem tri_init (n : ℕ) : FlowDeg δ ((n-1)^2) (truncate 22 (init n (planeWitt k p 1))) := by
  intro j
  rw [coeff_truncate,init,select,coeff_mk]
  split
  · next hj =>
    rw [planeWitt,aevalIdentity,coeff_mk,dite_eq_left j.isLt]
    erw [triScale_X]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    refine (natDegree_X_pow_le _).trans ?_
    change j.val^2 * p^j.val ≤ _
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  · simp

theorem tri_slope (i j : Fin 5) : FlowDeg δ 0 (truncate 22 (pairSlope k p i j)) := by
  intro n
  rw [coeff_truncate,pairSlope,WittVector.map_coeff,triScale_C,natDegree_C]
  exact Nat.zero_le _

theorem tri_slope_base [CharP k p] (hp : 4 < p) (i j : Fin 5) (hij : i ≠ j) :
    ∃ c : k, c ≠ 0 ∧ (pairSlope k p i j).coeff 0 = MvPolynomial.C c := by
  have he := congrArg (WittVector.constantCoeff) (pairSlope_mul k p hp i j hij)
  rw [map_mul,map_one] at he
  have hn : (pairSlope k p i j).coeff 0 ≠ 0 := right_ne_zero_of_mul_eq_one he
  rw [pairSlope,WittVector.map_coeff] at hn ⊢
  exact ⟨_,fun h => hn (by rw [h,map_zero]),rfl⟩

#print axioms tri_init
#print axioms tri_slope_base
end
end Buchi.S6
