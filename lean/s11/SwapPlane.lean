import Mathlib

open Polynomial
namespace Buchi.S11
noncomputable section

def swapPlane (k : Type) [Field k] : k[X][X] ≃+* k[X][X] :=
  Bivariate.swap.toRingEquiv

@[simp] theorem swapPlane_C_X (k : Type) [Field k] : swapPlane k (C X) = X :=
  Bivariate.swap_X

@[simp] theorem swapPlane_X (k : Type) [Field k] : swapPlane k X = C X :=
  Bivariate.swap_Y

theorem swapPlane_involutive (k : Type) [Field k] : Function.Involutive (swapPlane k) :=
  Bivariate.swap_swap_apply

variable {k : Type} [Field k]

@[simp] theorem swapPlane_C_C (b : k) : swapPlane k (C (C b)) = C (C b) :=
  Bivariate.swap_C_C b

@[simp] theorem swapPlane_swapPlane (F : k[X][X]) : swapPlane k (swapPlane k F) = F :=
  swapPlane_involutive k F

theorem swapPlane_coeff (F : k[X][X]) (i j : ℕ) :
    ((swapPlane k F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, coeff_add, coeff_add]
  | monomial n f =>
    change ((Bivariate.swap (monomial n f)).coeff i).coeff j = _
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul,
      coeff_X_pow, coeff_monomial]
    by_cases h : j = n <;> simp [h, Ne.symm]

/-- The highest X exponent in a fixed Y row after swapping is the index
of a nonzero pre-swap row containing the original X exponent. -/
private theorem swapped_top (F : k[X][X]) (j : ℕ) (hj : j ∈ (swapPlane k F).support) :
    ∃ i ∈ F.support, ((swapPlane k F).coeff j).natDegree + j ≤ (F.coeff i).natDegree + i := by
  let i := ((swapPlane k F).coeff j).natDegree
  have hi : ((swapPlane k F).coeff j).coeff i ≠ 0 :=
    leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj)
  rw [swapPlane_coeff] at hi
  refine ⟨i, mem_support_iff.mpr (fun h => hi (by rw [h, coeff_zero])), ?_⟩
  rw [Nat.add_comm]
  exact Nat.add_le_add_right (le_natDegree_of_ne_zero hi) i

theorem swap_degree (F : k[X][X]) (d : ℕ)
    (hf : ∀ j ∈ F.support, (F.coeff j).natDegree + j ≤ d) :
    ∀ j ∈ (swapPlane k F).support, ((swapPlane k F).coeff j).natDegree + j ≤ d := by
  intro j hj
  obtain ⟨i,hi,h⟩ := swapped_top F j hj
  exact h.trans (hf i hi)

theorem swap_degree_lt (F : k[X][X]) (d : ℕ)
    (hf : ∀ j ∈ F.support, (F.coeff j).natDegree + j < d) :
    ∀ j ∈ (swapPlane k F).support, ((swapPlane k F).coeff j).natDegree + j < d := by
  intro j hj
  obtain ⟨i,hi,h⟩ := swapped_top F j hj
  exact h.trans_lt (hf i hi)

end
end Buchi.S11
