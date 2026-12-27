import Mathlib

/-! §2. Evaluation of projection coefficients at a small positive integer.
Zero coefficient vectors never impose a separation constraint. -/

namespace Buchi.S2.ProjectChoice
noncomputable section
open Polynomial Finset

def Z {R : Type} [CommSemiring R] (t : ℕ) (a : Fin 5 → R) : R :=
  ∑ i, (t : R)^i.val * a i

variable {k : Type} [Field k]

def form (a : Fin 5 → k) : k[X] := ∑ i, C (a i) * X^i.val

lemma form_eval (t : ℕ) (a : Fin 5 → k) : (form a).eval (t:k) = Z t a := by
  simp only [form, Z, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

lemma form_ne {a : Fin 5 → k} (ha : a ≠ 0) : form a ≠ 0 := by
  intro hz
  apply ha
  funext i
  have hi : (form a).coeff i.val = a i := by
    rw [form, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hji
      simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
  simpa only [hz, coeff_zero, Pi.zero_apply] using hi.symm

lemma form_degree (a : Fin 5 → k) : (form a).natDegree ≤ 4 := by
  unfold form
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

def bad (U : ℕ) (a : Fin 5 → k) : Finset ℕ := by
  classical
  exact (Icc 1 U).filter fun t => a ≠ 0 ∧ Z t a = 0

theorem mem_bad {U t : ℕ} {a : Fin 5 → k} :
    t ∈ bad U a ↔ t ∈ Icc 1 U ∧ a ≠ 0 ∧ Z t a = 0 := by
  classical
  exact mem_filter

/-- One nontrivial obstruction excludes at most four parameters,
regardless of the field of its coefficients. -/
theorem bad_card [CharZero k] (U : ℕ) (a : Fin 5 → k) : (bad U a).card ≤ 4 := by
  classical
  rw [← card_image_of_injective (bad U a) (Nat.cast_injective (R := k))]
  refine (card_le_degree_of_subset_roots ?_).trans (form_degree a)
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (Finset.mem_val.mp hx)
  obtain ⟨_,ha,hz⟩ := mem_bad.mp ht
  exact (mem_roots (form_ne ha)).mpr (by rw [IsRoot, form_eval]; exact hz)

theorem Z_sub (t : ℕ) (a b : Fin 5 → k) : Z t (a-b) = Z t a - Z t b := by
  simp only [Z, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem Z_div (t : ℕ) (a : Fin 5 → k) (c : k) :
    Z t (fun i => a i / c) = Z t a / c := by
  simp only [Z, sum_div, mul_div_assoc]

#print axioms bad_card
end
end Buchi.S2.ProjectChoice
