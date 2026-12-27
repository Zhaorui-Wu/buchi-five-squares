import Mathlib
open Polynomial
open scoped Pointwise

namespace Buchi.S9
variable {σ K : Type*} [Field K]

/-- A Z-monomial in the coefficient of t^n has weight at most n.
    The other coordinates can also contribute to the t-degree. -/
def SlotBound (w : σ → ℕ) (f : (MvPolynomial σ K)[X]) : Prop :=
  ∀ n, ∀ d ∈ (f.coeff n).support, Finsupp.weight w d ≤ n

namespace SlotBound
variable {w : σ → ℕ} {f g : (MvPolynomial σ K)[X]}

theorem add (hf : SlotBound w f) (hg : SlotBound w g) : SlotBound w (f+g) := by
  classical
  intro n d hd
  rw [coeff_add] at hd
  exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hf n d) (hg n d)

theorem mul (hf : SlotBound w f) (hg : SlotBound w g) : SlotBound w (f*g) := by
  classical
  intro n d hd
  rw [coeff_mul] at hd
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hi')
  rw [map_add, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hi]
  exact Nat.add_le_add (hf _ _ ha) (hg _ _ hb)

theorem scalar (w : σ → ℕ) (f : K[X]) :
    SlotBound w (f.map MvPolynomial.C) := by
  classical
  intro n d hd
  rw [coeff_map, MvPolynomial.support_C] at hd
  split at hd
  · simp at hd
  · rw [Finset.mem_singleton] at hd
    simp [hd]

theorem term (w : σ → ℕ) (n : ℕ) (c : MvPolynomial σ K)
    (h : ∀ d ∈ c.support, Finsupp.weight w d ≤ n) :
    SlotBound w (X^n*C c) := by
  intro j d hd
  rw [mul_comm, coeff_C_mul_X_pow] at hd
  split at hd
  · subst j
    exact h _ hd
  · simp at hd

theorem slot (w : σ → ℕ) (i : σ) :
    SlotBound w ((X^(w i) : (MvPolynomial σ K)[X]) * C (MvPolynomial.X i)) := by
  apply term
  intro d hd
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  simp [hd, Finsupp.weight_single]

theorem specialize (hf : SlotBound w f) {b : ℕ} (hb : f.natDegree ≤ b) :
    ∀ d ∈ (f.eval 1).support, Finsupp.weight w d ≤ b := by
  classical
  intro d hd
  rw [eval_eq_sum, Polynomial.sum_def] at hd
  simp only [one_pow, mul_one] at hd
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  exact (hf i d hi').trans ((le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hb)

end SlotBound

#print axioms SlotBound.specialize
end Buchi.S9
