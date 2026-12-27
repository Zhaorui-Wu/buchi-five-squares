import Mathlib

namespace Buchi.Witt
open WittVector
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

/-- The kernel of the base-slot map is nilpotent *after* truncation,
    without a perfection hypothesis on the coefficient algebra. -/
theorem base_nil (x : WittVector p R) (hx : x.coeff 0 = 0) (n : ℕ) :
    (truncate n x)^n = 0 := by
  let y := WittVector.mk p (fun i => x.coeff (i+1))
  have hy : x = verschiebung y := by
    ext i
    cases i with
    | zero => rw [hx, verschiebung_coeff_zero]
    | succ i => rw [verschiebung_coeff_succ]; rfl
  have hpow (k : ℕ) : ∃ z : WittVector p R, x^k = verschiebung^[k] z := by
    induction k with
    | zero => exact ⟨1, pow_zero x⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      rw [pow_succ, hz, hy]
      exact ⟨_, iterate_verschiebung_mul z y k 1⟩
  rw [← map_pow]
  obtain ⟨z,hz⟩ := hpow n
  rw [hz]
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate, TruncatedWittVector.coeff_zero]
  exact iterate_verschiebung_coeff_eq_zero z i.isLt

theorem squareDiv {S : Type} [CommRing S] (a t : S) (n : ℕ) (h : (t-a)^n = 0) :
    a^2 ∣ t^(n+1) := by
  conv_rhs => rw [← add_sub_cancel_left a t] 
  rw [show a + t - a = a + (t-a) by ring, add_pow]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : 2 ≤ i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow a hi) _) _
  · have he : (t-a)^(n+1-i) = 0 := pow_eq_zero_of_le (by omega) h
    rw [he, mul_zero, zero_mul]
    exact dvd_zero _

/-- A strengthened denominator-clearing step, exponent n+1 rather
    than n+2. At n=22 the existing exponent 24 works a fortiori. -/
theorem clearSquare (a : WittVector p R) (n : ℕ) :
    (truncate n a)^2 ∣ (truncate n (teichmuller p (a.coeff 0)))^(n+1) := by
  apply squareDiv
  rw [← map_sub]
  apply base_nil
  change (WittVector.constantCoeff : WittVector p R →+* R) (teichmuller p (a.coeff 0) - a) = 0
  rw [map_sub]
  exact sub_self _

#print axioms base_nil
#print axioms clearSquare
end Buchi.Witt
