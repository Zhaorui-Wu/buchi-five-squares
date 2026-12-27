import Mathlib
open Polynomial WittVector
namespace Buchi.S9
noncomputable section
variable (p : ℕ) [Fact p.Prime] {K : Type*} [CommRing K]

/-- First carry polynomial for [x]+[t]. -/
def carry (x : K) : K[X] :=
  (teichmuller p (C x) + teichmuller p (X : K[X])).coeff 1

theorem carry_zero (x : K) : (carry p x).coeff 0 = 0 := by
  rw [← Polynomial.constantCoeff_apply, carry, ← WittVector.map_coeff]
  simp

theorem ghost_carry (x : K) :
    (p : K[X]) * carry p x + (X + C x)^p = C x ^ p + X ^ p := by
  have h := map_add (ghostComponent 1)
    (teichmuller p (C x)) (teichmuller p (X : K[X]))
  rw [ghostComponent_apply, ghostComponent_apply, ghostComponent_apply, wittPolynomial_one] at h
  simp only [MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, map_add, map_mul, map_pow, map_natCast, map_intCast,
    Int.cast_natCast, WittVector.add_coeff_zero, teichmuller_coeff_zero,
    teichmuller_coeff_pos p _ 1 Nat.one_pos, mul_zero, zero_add] at h
  rw [add_comm X (C x)]
  exact h

theorem carry_integer : (carry p (X : ℤ[X])).coeff 1 = - X^(p-1) := by
  have h := congrArg (fun f : ℤ[X][X] => f.coeff 1) (ghost_carry p X)
  have hp := (Fact.out : p.Prime).one_lt
  have hne : p ≠ 1 := ne_of_gt hp
  simp only [coeff_add, coeff_X_add_C_pow, coeff_X_pow,
    coeff_natCast_mul, ← C_pow, coeff_C] at h
  apply mul_left_cancel₀ (show (p : ℤ[X]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simp [Ne.symm hne] at h
  linear_combination h

theorem carry_one (x : K) : (carry p x).coeff 1 = -x^(p-1) := by
  let f : ℤ[X] →+* K := eval₂RingHom (Int.castRingHom K) x
  have he : f X = x := by simp [f]
  have hh : (carry p (X : ℤ[X])).map f = carry p x := by
    change (Polynomial.mapRingHom f) _ = _
    rw [carry, ← WittVector.map_coeff]
    simp [carry, he]
  rw [← hh, coeff_map, carry_integer, map_neg, map_pow, he]

#print axioms carry_one
end
end Buchi.S9
