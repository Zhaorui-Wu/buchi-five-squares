import WittCarry

open Polynomial WittVector
namespace Buchi.S9
noncomputable section
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K]

/-- The ghost comparison is used only over a characteristic-zero domain. -/
private theorem shiftOne_free [IsDomain K] [CharZero K] (Z : WittVector p K) :
    (WittVector.map C Z + teichmuller p (X : K[X])).coeff 1 =
      C (Z.coeff 1) + carry p (Z.coeff 0) := by
  have h := map_add (ghostComponent 1) (WittVector.map C Z) (teichmuller p (X : K[X]))
  rw [ghostComponent_apply, ghostComponent_apply, ghostComponent_apply, wittPolynomial_one] at h
  simp only [MvPolynomial.aeval_X, map_add, map_mul, map_pow,
    map_natCast, WittVector.add_coeff_zero,
    WittVector.map_coeff, teichmuller_coeff_zero, teichmuller_coeff_pos p _ 1 Nat.one_pos,
    mul_zero, zero_add] at h
  apply mul_left_cancel₀ (show (p : K[X]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  linear_combination h - ghost_carry p (Z.coeff 0)

/-- First positive coordinate of an arbitrary Witt vector shifted by [X].
Specialization from a free integral ring avoids cancelling p in the target. -/
theorem shiftOne (x : K) (Z : WittVector p K) (h : Z.coeff 0 = x) :
    (WittVector.map C Z + teichmuller p (X : K[X])).coeff 1 =
      C (Z.coeff 1) + carry p x := by
  subst x
  let Y : WittVector p (MvPolynomial ℕ ℤ) := WittVector.mk p MvPolynomial.X
  let e : MvPolynomial ℕ ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) Z.coeff
  have he (n : ℕ) : e (Y.coeff n) = Z.coeff n := by simp [Y,e]
  have hz : WittVector.map (Polynomial.mapRingHom e) (WittVector.map C Y) = WittVector.map C Z := by
    ext n
    simp [he]
  have ha := congrArg (Polynomial.mapRingHom e) (shiftOne_free p Y)
  rw [map_add, carry, ← WittVector.map_coeff (Polynomial.mapRingHom e),
    ← WittVector.map_coeff (Polynomial.mapRingHom e)] at ha
  simp only [map_add, hz, WittVector.map_teichmuller, Polynomial.coe_mapRingHom,
    Polynomial.map_X, Polynomial.map_C, he] at ha
  exact ha

#print axioms shiftOne
end
end Buchi.S9
