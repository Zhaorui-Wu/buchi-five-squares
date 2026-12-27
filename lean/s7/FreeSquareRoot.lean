import FirstNullCofactor

open WittVector
open scoped Ring
namespace Buchi.S7
noncomputable section

/-- One Newton correction for the inverse square root squares its error. -/
private theorem sqrt_nil {R : Type} [CommRing R] (z t : R) (ht : 2*t = 1)
    (n : ℕ) (u : R) (hu : (1-z*u^2)^(n+1) = 0) : ∃ r, r^2 = z := by
  induction n generalizing u with
  | zero =>
    rw [pow_one,sub_eq_zero] at hu
    exact ⟨z*u,by rw [mul_pow,pow_two z,mul_assoc,← hu,mul_one]⟩
  | succ n ih =>
    let e := 1-z*u^2
    have h : 1-z*(u*(1+t*e))^2 = e^2 * (2*t - t^2 + t^2*e) := by
      dsimp only [e]
      linear_combination -(1-z*u^2)*ht
    apply ih (u*(1+t*e))
    rw [h,mul_pow,← pow_mul,pow_eq_zero_of_le (by omega : n+1+1 ≤ 2*(n+1)) hu,zero_mul]

theorem free_square_root {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} [Fact p.Prime]
    [CharP L p] (hp : 21 < p) (z : TruncatedWittVector p 22 L) (hz : z.coeff 0 ≠ 0) :
    ∃ r, r^2 = z := by
  have h2 : IsUnit (2 : TruncatedWittVector p 22 L) := by
    simpa [Nat.factorial] using factorial_unit22 p L hp 2 (by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.coeff 0)⁻¹ zero_lt_two
  apply sqrt_nil z _ (Ring.mul_inverse_cancel _ h2) 21 (teich22 p a)
  have h : base22 p L (1-z*teich22 p a ^ 2) = 0 := by
    have he : base22 p L (teich22 p a) = a := by
      change (truncate 22 (teichmuller p a)).coeff 0 = a
      rw [coeff_truncate]
      exact teichmuller_coeff_zero _ _
    rw [map_sub,map_one,map_mul,map_pow,he,ha]
    change 1 - z.coeff 0 * (z.coeff 0)⁻¹ = 0
    rw [mul_inv_cancel₀ hz,sub_self]
  obtain ⟨x,hx⟩ := truncate_surjective (p := p) (n := 22) (R := L) (1-z*teich22 p a ^ 2)
  rw [← hx] at h ⊢
  exact Buchi.Witt.base_nil x h 22

#print axioms free_square_root
end
end Buchi.S7
