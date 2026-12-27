import ShiftKernelSmall
import ShiftKernelMatrix

namespace Buchi.S5
noncomputable section
open Polynomial

namespace Shift
variable {n d e : ℕ} (P : Fin n → ℤ[X]) (v : Cols n d e → ℤ)
    (hd : ∀ i, (P i).natDegree + e ≤ d) (hz : (system P d e).mulVec v = 0)

theorem degree_product (i : Fin n) (h : (P i).natDegree + e ≤ d) :
    (P i * aux v i).natDegree ≤ d :=
  natDegree_mul_le.trans ((Nat.add_le_add_left (aux_degree v i) _).trans h)

include hd hz

theorem nonzero_left (hp : ∀ i, P i ≠ 0) (hv : v ≠ 0) :
    (fun a b : Fin (d+1) => v (.inl (a,b))) ≠ 0 := by
  intro he
  have he' (a b : Fin (d+1)) : v (.inl (a,b)) = 0 := congrFun (congrFun he a) b
  apply hv
  funext z
  rcases z with ⟨a,b⟩|⟨i,u⟩
  · exact he' a b
  have hz' : P i * aux v i = 0 := by
    ext b
    rw [coeff_zero]
    by_cases hb : b < d + 1
    · simpa only [he',zero_mul,Finset.sum_const_zero] using kernel_coeff P v hz i ⟨b,hb⟩
    · exact coeff_eq_zero_of_natDegree_lt ((degree_product P v i (hd i)).trans_lt (by omega))
  have haux := (mul_eq_zero.mp hz').resolve_left (hp i)
  change v (.inr (i,u)) = 0
  rw [← aux_coeff v i u,haux,coeff_zero]

theorem divides_eval (i : Fin n) (y : ℤ) :
    (P i).eval y ∣ ∑ a : Fin (d+1), ∑ b : Fin (d+1),
      v (.inl (a,b)) * ((i.val:ℤ)+1)^a.val * y^b.val := by
  refine ⟨(aux v i).eval y,?_⟩
  rw [← eval_mul,eval_eq_sum_range' (Nat.lt_succ_of_le (degree_product P v i (hd i))) y,
    ← Fin.sum_univ_eq_sum_range,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [kernel_coeff P v hz i b,Finset.sum_mul]

end Shift

open Shift

/-- Integral rectangular interpolation with quotient degree e.
Both dimensions and the coefficient bound are independent of the entries. -/
theorem shift_kernel (n d e : ℕ) (P : Fin n → ℤ[X]) (B : ℝ) (hB : 1 ≤ B)
    (hc : 0 < n*(d+1)) (hm : n*(d+1) < (d+1)*(d+1)+n*(e+1))
    (hp : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).natDegree + e ≤ d)
    (hh : ∀ i b, |((P i).coeff b : ℝ)| ≤ B) :
    ∃ Q : Fin (d+1) → Fin (d+1) → ℤ, Q ≠ 0 ∧
      (∀ a b, |(Q a b:ℝ)| ≤
        ((((d+1)*(d+1)+n*(e+1) : ℕ):ℝ) * max ((n:ℝ)^d) B)^(n*(d+1))) ∧
      ∀ i : Fin n, ∀ y : ℤ, (P i).eval y ∣
        ∑ a, ∑ b, Q a b * ((i.val:ℤ)+1)^a.val * y^b.val := by
  have hr : Fintype.card (Rows n d) = n*(d+1) := by simp [Rows]
  have hs : Fintype.card (Cols n d e) = (d+1)*(d+1)+n*(e+1) := by simp [Cols]
  obtain ⟨v,hv,hz,hq⟩ := shift_small_kernel (system P d e) _
    (hB.trans (le_max_right _ _)) (entry_bound P B hB hh)
    (by rw [hr]; exact hc) (by rw [hr,hs]; exact hm)
  rw [hr,hs] at hq
  exact ⟨_, nonzero_left P v hd hz hp hv, fun a b => hq (.inl (a,b)), divides_eval P v hd hz⟩

#print axioms shift_kernel
end
end Buchi.S5
