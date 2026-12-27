import TaylorBridge

open Polynomial
namespace Buchi.S9

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The first P−1 positive Hasse derivatives of a polynomial in y^P vanish.
    The coefficients need not have P-th roots: map them by Frobenius instead. -/
theorem hasse_expand_zero (p a : ℕ) [Fact p.Prime] [CharP R p]
    (G : R[X]) (j : ℕ) (hj : 0 < j) (hjp : j < p^a) :
    hasseDeriv j (expand R (p^a) G) = 0 := by
  apply Polynomial.map_injective _ (iterateFrobenius_inj R p a)
  rw [Polynomial.map_zero, ← hasseDeriv_map, map_iterateFrobenius_expand, ← yShift_coeff,
    yShift, Polynomial.map_pow, taylor_pow]
  have ht : X ∣ yShift G - C G := by
    rw [X_dvd_iff, coeff_sub, yShift_coeff, hasseDeriv_zero', coeff_C_zero, sub_self]
  obtain ⟨A,hA⟩ := ht
  change (yShift G ^ (p^a)).coeff j = 0
  rw [sub_eq_iff_eq_add'.mp hA, ← mul_one ((C G + X * A) ^ (p^a)),
    frob_coeff p a _ _ _ _ hjp, coeff_one, ite_eq_right hj.ne', mul_zero]

/-- A divisor F of a polynomial in y^P occurs at least P times if F is
    prime and F_y ≠ 0. At step n, [t^n] detects the next copy of F. -/
theorem vertical_multiplicity (p a : ℕ) [Fact p.Prime] [CharP R p]
    (F G : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0)
    (hg : F ∣ expand R (p^a) G) : F ^ (p^a) ∣ expand R (p^a) G := by
  have ht : X ∣ yShift F - C F := by
    rw [X_dvd_iff, coeff_sub, yShift_coeff, hasseDeriv_zero', coeff_C_zero, sub_self]
  obtain ⟨A,hA⟩ := ht
  have he := sub_eq_iff_eq_add'.mp hA
  have h1 : A.coeff 0 = F.derivative := by
    have hx := yShift_coeff F 1
    rw [he, coeff_add, coeff_C, ite_eq_right (by decide), zero_add, coeff_X_mul,
      hasseDeriv_one'] at hx
    exact hx
  suffices ∀ n ≤ p^a, F ^ n ∣ expand R (p^a) G from this _ le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn0 : n = 0
    · simpa [hn0] using hg
    obtain ⟨Q, hQ⟩ := ih (by omega)
    have hz := hasse_expand_zero p a G n (Nat.pos_of_ne_zero hn0) hn
    rw [hQ, ← yShift_coeff, yShift, Polynomial.map_mul, Polynomial.map_pow,
      taylor_mul, taylor_pow] at hz
    change (yShift F ^ n * yShift Q).coeff n = 0 at hz
    have hd := top_mod F A (yShift Q) n
    rw [← he, hz, zero_sub, dvd_neg, h1, yShift_coeff, hasseDeriv_zero'] at hd
    have hdiv : F ∣ Q := (hf.dvd_or_dvd hd).resolve_left fun d =>
      hy (dvd_derivative_iff.mp (hf.dvd_of_dvd_pow d))
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ hdiv

/-- The contraction of the principal prime (F) along v ↦ y^P is
    exactly (Cstar), not just its radical. -/
theorem vertical_dvd_iff (p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Cstar : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0)
    (hc : expand R (p^a) Cstar = F ^ (p^a)) (G : R[X]) :
    Cstar ∣ G ↔ F ∣ expand R (p^a) G := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_mul, hc]
    exact dvd_mul_of_dvd_left (dvd_pow_self F hp.ne') _
  · intro hd
    obtain ⟨Q, hQ⟩ := vertical_multiplicity p a F G hf hy hd
    rw [← hc, mul_comm] at hQ
    have h := congrArg (contract (p^a)) hQ
    rw [contract_expand _ hp.ne', contract_mul_expand hp.ne', mul_comm] at h
    exact ⟨_, h⟩

/-- §9.3 over any coefficient domain, including K[x] and K[x,Z]. -/
theorem vertical_prime (p a : ℕ) [Fact p.Prime] [CharP R p]
    (F Cstar : R[X]) (hf : Prime F) (hy : F.derivative ≠ 0)
    (hc : expand R (p^a) Cstar = F ^ (p^a)) : Prime Cstar := by
  have h := vertical_dvd_iff p a F Cstar hf hy hc
  refine ⟨fun hz => ?_, fun hu => ?_, fun A B hd => ?_⟩
  · rw [hz, map_zero] at hc
    exact pow_ne_zero _ hf.ne_zero hc.symm
  · have hd := (h 1).mp hu.dvd
    rw [map_one] at hd
    exact hf.not_isUnit (isUnit_of_dvd_one hd)
  · rw [h, map_mul] at hd
    rw [h, h]
    exact hf.dvd_or_dvd hd

#print axioms vertical_prime
end Buchi.S9
