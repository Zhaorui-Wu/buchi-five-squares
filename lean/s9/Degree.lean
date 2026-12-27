import Mathlib
open Polynomial Finset

namespace Buchi.S9

variable {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A[X]}
    {f g : R[X]} {d e : ℕ}

/-- Encode the coefficient variables by scaling each one by t^weight.
    The base variable y (outer polynomial) has weight one. -/
def Fits (σ : R →+* A[X]) (d : ℕ) (f : R[X]) : Prop :=
  ∀ i j, (σ (f.coeff i)).coeff j ≠ 0 → i + j ≤ d

theorem Fits.mul (hf : Fits σ d f) (hg : Fits σ e g) : Fits σ (d + e) (f*g) := by
  intro i j h
  rw [coeff_mul, map_sum, finsetSum_coeff] at h
  obtain ⟨⟨a,b⟩,hab,h₁⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_mul, coeff_mul] at h₁
  obtain ⟨⟨u,v⟩,huv,h₂⟩ := exists_ne_zero_of_sum_ne_zero h₁
  have h₃ : a + b = i := mem_antidiagonal.mp hab
  have h₄ : u + v = j := mem_antidiagonal.mp huv
  have h₅ := hf a u (left_ne_zero_of_mul h₂)
  have h₆ := hg b v (right_ne_zero_of_mul h₂)
  omega

theorem Fits.pow (hf : Fits σ d f) (n : ℕ) : Fits σ (n*d) (f^n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    intro i j h
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · omega
      · simp [coeff_one, hj] at h
    · simp [coeff_one, hi] at h
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem Fits.hasse (hf : Fits σ d f) (n : ℕ) : Fits σ (d-n) (hasseDeriv n f) := by
  intro i j h
  rw [hasseDeriv_coeff, map_mul, map_natCast, coeff_natCast_mul] at h
  have hh := hf (i+n) j (right_ne_zero_of_mul h)
  omega

#print axioms Fits.hasse
#print axioms Fits.pow
end Buchi.S9
