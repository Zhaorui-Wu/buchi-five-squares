import FlowSquares
import Truncation

open WittVector
open scoped Ring
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
local notation "W" => TruncatedWittVector p 22 R

/-- Base coordinate as a ring map on the truncated Witt ring. -/
def base22 : W →+* R where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (truncate (p := p) (R := R) 22),coeff_truncate]
    exact one_coeff_zero p R
  map_zero' := TruncatedWittVector.coeff_zero p 22 R 0
  map_add' x y := by
    obtain ⟨a,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) x
    obtain ⟨b,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) y
    rw [← map_add,coeff_truncate,coeff_truncate,coeff_truncate]
    exact add_coeff_zero _ _
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) x
    obtain ⟨b,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) y
    rw [← map_mul,coeff_truncate,coeff_truncate,coeff_truncate]
    exact mul_coeff_zero _ _

variable [CharP R p]

/-- Invert a factorial at the base and lift the inverse through the
    nilpotent kernel. The coefficient algebra need not be perfect or reduced. -/
theorem factorial_unit22 (hp : 21 < p) (m : ℕ) (hm : m ≤ 21) :
    IsUnit (m.factorial : W) := by
  have hprime := (Fact.out : p.Prime)
  have hu : IsUnit (m.factorial : R) :=
    (CharP.isUnit_natCast_iff hprime).mpr (fun h =>
      (not_le_of_gt (hm.trans_lt hp)) (hprime.dvd_factorial.mp h))
  let y := teichmuller p (m.factorial : R)⁻¹ʳ
  let z := (m.factorial : WittVector p R) * y - 1
  have hz : z.coeff 0 = 0 := by
    change WittVector.constantCoeff z = 0
    dsimp only [z]
    rw [map_sub,map_mul,map_natCast,map_one]
    change (m.factorial : R) * (m.factorial : R)⁻¹ʳ - 1 = 0
    rw [Ring.mul_inverse_cancel _ hu,sub_self]
  have hn : IsNilpotent (truncate 22 z) := ⟨22,Buchi.Witt.base_nil z hz 22⟩
  have he := hn.isUnit_add_one
  rw [← map_one (truncate (p := p) (R := R) 22),← map_add] at he
  dsimp only [z] at he
  rw [sub_add_cancel,map_mul,map_natCast] at he
  exact isUnit_of_mul_isUnit_left he

variable {p R}

/-- Substitute the independent full Witt vectors, taking only the first
    22 slots, as required for the finite derivative exponential. -/
def wittFlow (T S : WittVector p R) (Y : Fin 5 → WittVector p R) (ξ : WittVector p R) :
    FlowVar → W :=
  flowAt (truncate 22 T) (truncate 22 S) (fun i => truncate 22 (Y i)) (truncate 22 ξ)

theorem wittFlow_squares (hp : 21 < p)
    (T S : WittVector p R) (Y : Fin 5 → WittVector p R) (ξ : WittVector p R)
    (hξ : ξ.coeff 0 = 0) (i : Fin 5) :
    flowMark (truncate 22 T) (wittFlow T S Y ξ (some none)) i =
      (wittFlow T S Y ξ (some (some i)))^2 +
        truncate 22 (flowMark T S i - Y i ^ 2) := by
  rw [map_sub,map_pow]
  have hm : truncate 22 (flowMark T S i) = flowMark (truncate 22 T) (truncate 22 S) i := by
    simp [flowMark]
  rw [hm]
  exact flow_squares _ _ (fun i => truncate 22 (Y i)) _
    (factorial_unit22 p R hp) (Buchi.Witt.base_nil ξ hξ 22) i

omit [CharP R p] in
theorem wittFlow_base (T S : WittVector p R) (Y : Fin 5 → WittVector p R) (ξ : WittVector p R)
    (hξ : ξ.coeff 0 = 0) (j : FlowVar) :
    (wittFlow T S Y ξ j).coeff 0 = (flowPoint T S Y j).coeff 0 := by
  change base22 p R (wittFlow T S Y ξ j) = _
  have ht : base22 p R (truncate 22 ξ) = 0 := by
    change (truncate 22 ξ).coeff 0 = 0
    rw [coeff_truncate]
    exact hξ
  rw [wittFlow,flowAt,flow_base _ _ _ _ _ ht,MvPolynomial.eval_X]
  rcases j with _|(_|i) <;> simp [flowPoint,base22]

#print axioms factorial_unit22
#print axioms wittFlow_squares
#print axioms wittFlow_base
end
end Buchi.S7
