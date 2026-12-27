import TriLead

open WittVector Polynomial Buchi.S7
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "δ" => triScale k p
local notation "c₀" => (MvPolynomial.C (σ := XY) : k →+* R)

theorem tri_remainder (i j : Fin 5) (U : W) (hu : FlowDeg δ 0 (truncate 22 U))
    (n : Fin 22) (hn : 0 < n.val) :
    (δ ((pairSlope k p i j * (init n.val (planeWitt k p 1) - U -
      ((j.val:W)^2 - (i.val:W)^2))).coeff n.val)).natDegree < n.val^2 * p^n.val := by
  have hc : FlowDeg δ 0 (truncate 22 ((j.val:W)^2 - (i.val:W)^2)) := by
    simp only [map_sub,map_pow,map_natCast]
    exact ((FlowDeg.nat δ j.val).pow_const _).sub ((FlowDeg.nat δ i.val).pow_const _)
  let d := (n.val - 1)^2
  have hr := ((tri_init k p n.val).sub (hu.mono (Nat.zero_le d))).sub (hc.mono (Nat.zero_le d))
  have h := (hr.mul_const (tri_slope k p i j)) n
  rw [← map_sub, ← map_sub,mul_comm _ (truncate 22 (pairSlope k p i j)),← map_mul,coeff_truncate] at h
  refine h.trans_lt (Nat.mul_lt_mul_of_pos_right ?_ (pow_pos (Fact.out : p.Prime).pos _))
  exact Nat.pow_lt_pow_left (by omega) (by decide)


omit [Fact p.Prime] in
theorem tri_fixed (v : XY) :
    (δ (MvPolynomial.X v)).natDegree ≤ triWeight p v ∧
    ∃ c : k, c ≠ 0 ∧ (δ (MvPolynomial.X v)).coeff (triWeight p v) =
      MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single Lattice.v0 0) c := by
  rw [triScale_X]
  refine ⟨?_,1,one_ne_zero,?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_pow_le _)
  · rw [coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul,Finsupp.single_zero,add_zero]
    rfl

omit [Fact p.Prime] in
theorem tri_affine_top (v : XY) (F : R[X]) (hF : F.natDegree < triWeight p v)
    (c : k) (hc : c ≠ 0) (G : R[X])
    (hg : G = F + X ^ triWeight p v * C (c₀ c * MvPolynomial.X v)) :
    G.natDegree ≤ triWeight p v ∧
    ∃ b : k, b ≠ 0 ∧ G.coeff (triWeight p v) =
      MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single Lattice.v0 0) b := by
  rw [hg]
  refine ⟨?_,c,hc,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le hF.le
      (natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact natDegree_X_pow_le _)))
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt hF,zero_add,coeff_mul_C,coeff_X_pow,
      ite_eq_left rfl,one_mul,Finsupp.single_zero,add_zero]
    exact MvPolynomial.C_mul_X_eq_monomial

end
end Buchi.S6
