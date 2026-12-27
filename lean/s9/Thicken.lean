import Mathlib

open Polynomial
namespace Buchi.S9

variable {R : Type*} [CommRing R]

/-- Only linear terms can survive in the top coefficient modulo F. -/
theorem top_mod (F : R) (A Q : R[X]) (n : ℕ) :
    F ∣ (((C F + X * A)^n * Q).coeff n - (A.coeff 0)^n * Q.coeff 0) := by
  induction n generalizing Q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, add_mul, mul_add, coeff_add,
      mul_left_comm _ (C F), coeff_C_mul,
      mul_assoc X, mul_left_comm _ X, coeff_X_mul,
      pow_succ, mul_assoc (_ ^ n : R), add_sub_assoc]
    apply dvd_add (dvd_mul_right F _)
    simpa only [mul_coeff_zero] using ih (A * Q)

/-- Frobenius error stays in the thickened ideal. -/
theorem frob_coeff (p a : ℕ) [Fact p.Prime] [CharP R p] (F : R)
    (A V : R[X]) (j : ℕ) (hj : j < p^a) :
    (((C F + X * A)^(p^a)) * V).coeff j = F^(p^a) * V.coeff j := by
  rw [add_pow_char_pow _ _ p a, add_mul, coeff_add, ← map_pow, coeff_C_mul,
    mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (not_le.mpr hj), add_zero]

/-- (9.2) to a nonvanishing coefficient in (9.3), with any translated V.
    Q and L here denote their full translates, not just the constant terms. -/
theorem thicken (p a : ℕ) [Fact p.Prime] [CharP R p] (F : R) (hf : Prime F)
    (A Q L V : R[X]) (hq : ¬ F ∣ Q.coeff 0) (ha : ¬ F ∣ A.coeff 0)
    (h : Q = L + (C F + X * A) * V) :
    let n := p^a - 1
    let T := C F + X * A
    ¬ F ∣ (T^n * Q).coeff n ∧
    (T^n * Q).coeff n = (T^n * L).coeff n + F^(p^a) * V.coeff n := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  dsimp only
  constructor
  · intro hd
    have hh := dvd_sub hd (top_mod F A Q (p^a-1))
    rw [sub_sub_cancel] at hh
    exact (hf.dvd_or_dvd hh).elim (fun e => ha (hf.dvd_of_dvd_pow e)) hq
  · rw [h, mul_add, coeff_add, ← mul_assoc _ (C F + X * A), ← pow_succ,
       Nat.sub_add_cancel hp, frob_coeff p a _ _ _ _ (by omega)]

#print axioms thicken

/-- Filtering exponents using the top Hasse derivative (no Lucas theorem needed). -/
theorem residue (p a : ℕ) [Fact p.Prime] [CharP R p] (Q : R[X]) :
    ∃ G : R[X], hasseDeriv (p^a - 1) Q = expand R (p^a) G := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨contract (p^a) (hasseDeriv (p^a - 1) Q), ?_⟩
  ext j
  rw [coeff_expand hp, coeff_contract hp.ne']
  split_ifs with hj
  · rw [Nat.div_mul_cancel hj]
  have hpos := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hj)
  have hr := Nat.mod_lt j hp
  have hsplit : j + (p^a - 1) = (j / p^a + 1) * p^a + (j % p^a - 1) := by
    rw [add_mul, one_mul, Nat.mul_comm (j / p^a)]
    have := Nat.mod_add_div j (p^a)
    omega
  have hu : X ∣ ((X + 1 : R[X])^(j / p^a + 1) - C 1) := by
    rw [X_dvd_iff]
    simp [coeff_X_add_one_pow]
  obtain ⟨A,hA⟩ := hu
  rw [hasseDeriv_coeff, ← coeff_X_add_one_pow R, hsplit, pow_add, pow_mul,
      sub_eq_iff_eq_add'.mp hA, frob_coeff p a _ _ _ _ (by omega),
      coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      mul_zero, zero_mul]

#print axioms residue
end Buchi.S9
