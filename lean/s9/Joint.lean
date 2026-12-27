import Degree
open Polynomial
namespace Buchi.S9
noncomputable section

variable {S : Type} [CommRing S]

/-- Write u for the translation parameter and z for the weight parameter.
    Change S[u] to S[u][z] with u ↦ uz and with coefficients scaled by σ. -/
def joint (σ : S →+* S[X]) : S[X] →+* S[X][X] :=
  eval₂RingHom (mapRingHom C |>.comp σ) (C X * X)

theorem joint_coeff (σ : S →+* S[X]) (f : S[X]) (i j : ℕ) :
    ((joint σ f).coeff (j+i)).coeff i = (σ (f.coeff i)).coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial k r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hc : joint σ (C r) = (σ r).map C := by simp [joint]
    have hx : joint σ X = C X * X := by simp [joint]
    rw [hc, hx, mul_pow, ← mul_assoc, ← map_pow, coeff_mul_X_pow', coeff_C_mul_X_pow]
    split
    · rw [coeff_mul_C, coeff_map, coeff_C_mul_X_pow]
      split
      · subst k; simp
      · simp
    · have : i ≠ k := by omega
      simp [this]

theorem shift_degree (σ : S →+* S[X]) (τ : S →+* S[X])
    (comm : ∀ f, joint σ (τ f) = (σ f).map τ) (f : S) (d : ℕ)
    (h : (σ f).natDegree ≤ d) : Fits σ d (τ f) := by
  intro i j hne
  rw [← joint_coeff, comm, coeff_map] at hne
  by_contra! hh
  have hzero : (σ f).coeff (j+i) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero, map_zero, coeff_zero] at hne
  exact hne rfl

#print axioms shift_degree
end
end Buchi.S9
