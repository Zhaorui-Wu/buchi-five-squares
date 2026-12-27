import SecondTopBound
import TriLead
import SecondMaps

open WittVector Polynomial Buchi.S7 Buchi.S6.Lattice
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "V" => planeWitt k p 1
local notation "δ" => triScale k p
local notation "B" => (MvPolynomial.X v0 : R)
local notation "C₀" => (MvPolynomial.C : k →+* R)

theorem second_square_slot (n : Fin 22) (hn : 0 < n.val) :
    (V^2).coeff n.val = ((init n.val V)^2).coeff n.val +
      (2*B)^(p^n.val) * (V).coeff n.val := by
  have he : V^2 = (init n.val V)^2 + (V + init n.val V) * tail n.val V := by
    have ht := init_add_tail V n.val
    rw [show tail n.val V = V - init n.val V from eq_sub_of_add_eq' ht]
    ring
  have h₀ : (V).coeff 0 = B :=
    aevalIdentityIdentity (p := p) (dep := depInProof 2 22) (l := 1) (i := 0) (by decide)
  have hi : (init n.val V).coeff 0 = B := by
    rw [init,select,coeff_mk,ite_eq_left hn,h₀]
  rw [he,add_tail_mul,add_coeff_zero,h₀,hi,two_mul]

private theorem second_error (i j : Fin 5) (n : Fin 22) :
    (δ ((secondS k p i j (init n.val (V^2))).coeff n.val)).natDegree ≤
      (n.val-1)*n.val*p^n.val := by
  have ha := tri_slope k p i j
  have hu := (tri_plane k p).pow_const 2
  have hc := ((FlowDeg.nat (p := p) δ j.val).pow_const 2).sub
    ((FlowDeg.nat (p := p) δ i.val).pow_const 2)
  have hb := second_drop_bound k p n
  have hd : FlowDeg δ ((n.val-1)*n.val)
      (truncate 22 (secondS k p i j (init n.val (V^2)))) := by
    rw [secondS,map_mul,map_sub,map_sub,map_pow,map_sub,map_pow,map_pow,
      map_natCast,map_natCast]
    simpa only [zero_add] using ha.mul ((hb.sub (hu.mono (Nat.zero_le _))).sub
      (hc.mono (Nat.zero_le _)))
  exact hd n

theorem second_square_split (i j : Fin 5) (n : Fin 22) (hn : 0 < n.val)
    (s : k) (hs : (pairSlope k p i j).coeff 0 = C₀ s) :
    ∃ z : R, (δ z).natDegree < n.val^2 * p^n.val ∧
      (secondS k p i j (V^2)).coeff n.val =
        z + C₀ ((s*2)^(p^n.val)) * B^(p^n.val) * (V).coeff n.val := by
  let a := (secondS k p i j (init n.val (V^2))).coeff n.val
  let b := ((init n.val V)^2).coeff n.val
  refine ⟨a + (C₀ s)^(p^n.val)*b,?_,?_⟩
  · rw [map_add,map_mul,map_pow,triScale_C]
    have hlt : (n.val-1)*n.val*p^n.val < n.val^2 * p^n.val := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hn)
        (pow_pos (Fact.out : p.Prime).pos _)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (lt_of_le_of_lt (max_le ?_ ?_) hlt)
    · exact second_error k p i j n
    · rw [← map_pow]
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add,Nat.mul_assoc]
      exact second_init_bound k p n.val n
  · rw [secondS,affine_slot,second_square_slot k p n hn,hs,map_pow,map_mul,map_ofNat]
    change a + (C₀ s)^(p^n.val) * (b + (2*B)^(p^n.val) * (V).coeff n.val) = _
    rw [mul_pow (2 : R),mul_pow (C₀ s)]
    ring

#print axioms second_square_split
end
end Buchi.S6
