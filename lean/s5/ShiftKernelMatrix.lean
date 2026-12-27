import Mathlib

namespace Buchi.S5.Shift
noncomputable section
open Polynomial

abbrev Rows (n d : ℕ) := Fin n × Fin (d+1)
abbrev Cols (n d e : ℕ) := Fin (d+1) × Fin (d+1) ⊕ Fin n × Fin (e+1)

variable {n d e : ℕ} (P : Fin n → ℤ[X])

/-- On the left we evaluate a power of X at the prescribed shift, keeping
one coefficient in Y. The right block is minus polynomial convolution. -/
def system (d e : ℕ) : Matrix (Rows n d) (Cols n d e) ℤ :=
  Matrix.of fun ib z => match z with
  | .inl ac => if ac.2 = ib.2 then ((ib.1.val:ℤ)+1)^ac.1.val else 0
  | .inr ju => if ju.1 = ib.1 then -((P ib.1 * X^ju.2.val).coeff ib.2.val) else 0

theorem entry_bound (B : ℝ) (hB : 1 ≤ B) (hh : ∀ i b, |((P i).coeff b : ℝ)| ≤ B)
    (ib : Rows n d) (z : Cols n d e) :
    |(system P d e ib z : ℝ)| ≤ max ((n:ℝ)^d) B := by
  have hb := (zero_le_one.trans hB).trans (le_max_right ((n:ℝ)^d) _)
  rcases ib with ⟨i,b⟩
  rcases z with ⟨a,c⟩|⟨j,u⟩
  · simp only [system,Matrix.of_apply]
    split
    · apply le_trans _ (le_max_left _ _)
      push_cast
      rw [abs_of_nonneg (by positivity)]
      have hle : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
      exact (pow_le_pow_left₀ (by positivity) hle _).trans
        (pow_le_pow_right₀ hn (Nat.le_of_lt_succ a.isLt))
    · rw [Int.cast_zero,abs_zero]
      exact hb
  · simp only [system,Matrix.of_apply,coeff_mul_X_pow']
    split_ifs
    · rw [Int.cast_neg,abs_neg]
      exact (hh _ _).trans (le_max_right _ _)
    all_goals simp only [neg_zero,Int.cast_zero,abs_zero]; exact hb

variable (v : Cols n d e → ℤ)

/-- Auxiliary polynomial at shift i, with coefficients given by the second block. -/
def aux (i : Fin n) : ℤ[X] :=
  ∑ u : Fin (e+1), monomial u.val (v (.inr (i,u)))

theorem aux_degree (i : Fin n) : (aux v i).natDegree ≤ e := by
  apply natDegree_sum_le_of_forall_le
  intro u _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ u.isLt)

theorem aux_coeff (i : Fin n) (u : Fin (e+1)) :
    (aux v i).coeff u.val = v (.inr (i,u)) := by
  rw [aux,finsetSum_coeff,Finset.sum_eq_single u]
  · rw [coeff_monomial_same]
  · intro u' _ hne
    exact coeff_monomial_of_ne _ (fun h => hne (Fin.ext h.symm))
  · simp

theorem convolution (i : Fin n) (b : Fin (d+1)) :
    (P i * aux v i).coeff b.val =
      ∑ u : Fin (e+1), (P i * X^u.val).coeff b.val * v (.inr (i,u)) := by
  rw [aux,Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  rw [← C_mul_X_pow_eq_monomial,mul_comm (C _),← mul_assoc,coeff_mul_C]

theorem kernel_coeff (hz : (system P d e).mulVec v = 0)
    (i : Fin n) (b : Fin (d+1)) :
    (P i * aux v i).coeff b.val =
      ∑ a : Fin (d+1), v (.inl (a,b)) * ((i.val:ℤ)+1)^a.val := by
  have h := congrFun hz (i,b)
  rw [convolution]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    system,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,neg_mul,Pi.zero_apply] at h
  simpa only [mul_comm (v _)] using (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h :
    (∑ a : Fin (d+1), ((i.val:ℤ)+1)^a.val * v (.inl (a,b))) -
      (∑ u : Fin (e+1), (P i * X^u.val).coeff b.val * v (.inr (i,u))) = 0)).symm

end
end Buchi.S5.Shift
