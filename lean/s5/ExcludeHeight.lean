import VanishingRules
import ProjectionCaps

open Buchi.S11 Buchi.S11.Source06 Buchi.S10
namespace Buchi.S5

private theorem mul_height (x y : ℤ) :
    intLogHeight (x*y) ≤ intLogHeight x + intLogHeight y := by
  unfold intLogHeight
  rw [Int.cast_mul,abs_mul,← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (max_le
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
    (mul_le_mul (le_max_right ..) (le_max_right ..) (abs_nonneg _) (by positivity)))

private theorem product_height {α : Type} (s : Finset α) (r : α → ℤ) :
    intLogHeight (∏ i ∈ s, r i) ≤ ∑ i ∈ s, intLogHeight (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intLogHeight]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (mul_height _ _).trans (add_le_add le_rfl ih)

/-- This estimate also covers a zero determinant. -/
theorem exclude_det_height {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ℝ) (hh : 0 ≤ h) (ha : ∀ i j, intLogHeight (A i j) ≤ h) :
    intLogHeight A.det ≤ (n:ℝ)^2 + n*h := by
  have hab (i j) : |(A i j : ℝ)| ≤ Real.exp h :=
    (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (ha i j))
  have he := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.map fun z => (z:ℝ))
    (x := Real.exp h) hab
  rw [← Int.cast_det,Fintype.card_fin,nsmul_eq_mul] at he
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (Real.one_le_exp hh) (n := n))
  unfold intLogHeight
  refine (Real.log_le_log (by positivity) (max_le hp he)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  refine add_le_add ?_ le_rfl
  have hlog : Real.log (n:ℝ) ≤ n := by
    by_cases hz : n = 0
    · simp [hz]
    · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have hfac := Real.log_le_log (lt_of_lt_of_le zero_lt_one hf)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast n.factorial_le_pow)
  rw [Real.log_pow] at hfac
  rw [pow_two]
  exact hfac.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

private theorem exclude_budget (n M K : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hm : n^2 + 2*n + 11 ≤ 16*M) (hk : 1 ≤ K) :
    2*h + 2*h + 2*h + ((n:ℝ)^2 + n*(2*h)) + 5*h ≤ (K:ℝ)*(16*(M:ℝ)*h) := by
  have hb : (n:ℝ)^2 + 2*n + 11 ≤ 16*(M:ℝ) := by exact_mod_cast hm
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  linarith only [le_mul_of_one_le_right (sq_nonneg (n:ℝ)) hh]

theorem exclude_height (h : ℝ) (hh : 1 ≤ h) (x y t : ℤ) (v : ℕ → ℤ) (r : Fin 5 → ℤ)
    (hx : intLogHeight x ≤ 2*h) (hy : intLogHeight y ≤ 2*h) (ht : intLogHeight t ≤ 2*h)
    (hv : ∀ j ≤ 2*degreeCap, intLogHeight (v j) ≤ 2*h)
    (hr : ∀ j, intLogHeight (r j) ≤ h) :
    intLogHeight (x*y*t*(Matrix.of (fun i j : Fin (degreeCap+1) => v (i.val+j.val))).det *
      (∏ j, r j)) ≤ primeK * (16*(M₁ : ℝ)*h) := by
  have hd := exclude_det_height
    (Matrix.of (fun i j : Fin (degreeCap+1) => v (i.val+j.val))) (2*h) (by positivity)
    (fun i j => hv _ (by omega))
  have hp : intLogHeight (∏ j, r j) ≤ 5*h := by
    refine (product_height _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)).trans_eq (by simp)
  have hR : 0 < BuchiS8.R := by decide +kernel
  have hk : 1 ≤ primeK := Nat.mul_pos (Nat.pow_pos hR) invC_pos
  refine le_trans ?_ (exclude_budget (degreeCap+1) M₁ primeK h hh (by decide +kernel) hk)
  apply (mul_height _ _).trans
  refine add_le_add ((mul_height _ _).trans (add_le_add ?_ hd)) hp
  exact (mul_height _ _).trans (add_le_add ((mul_height _ _).trans (add_le_add hx hy)) ht)

#print axioms exclude_height
end Buchi.S5
