import Mathlib

/-! §5.1. A factorial divisibility bound for the shifted integers.
Removing either endpoint leaves two shorter intervals. Multiplying back
the missing endpoint and subtracting costs only their distance. Thus the
total loss is (n-1)!, stronger than the product of all pairwise gcd bounds. -/

namespace Buchi.S5

def shiftProduct (T : ℤ) (n : ℕ) : ℤ :=
  ∏ i ∈ Finset.range n, (T - ((i:ℤ)+1))

private theorem shift_last (T : ℤ) (n : ℕ) :
    shiftProduct T (n+1) = shiftProduct T n * (T - ((n:ℤ)+1)) :=
  Finset.prod_range_succ _ _

private theorem shift_first (T : ℤ) (n : ℕ) :
    shiftProduct T (n+1) = shiftProduct (T-1) n * (T-1) := by
  unfold shiftProduct
  rw [Finset.prod_range_succ']
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    push_cast
    ring

theorem shiftProduct_dvd {T Z : ℤ} {n : ℕ}
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → T - (i:ℤ) ∣ Z) :
    shiftProduct T n ∣ Z * ((n-1).factorial : ℤ) := by
  match n with
  | 0 => simp [shiftProduct]
  | n + 1 =>
    induction n generalizing T with
    | zero => simpa [shiftProduct] using hd 1 le_rfl le_rfl
    | succ n ih =>
      have hl := ih (T := T) (fun i hi hj => hd i hi (by omega))
      have hr := ih (T := T-1) (fun i hi hj => by
        rw [show T - 1 - (i:ℤ) = T - ((i+1 : ℕ):ℤ) by omega]
        exact hd (i+1) (by omega) (by omega))
      simp only [Nat.add_sub_cancel] at hl hr ⊢
      have h1 := mul_dvd_mul_right hl (T - (((n+1:ℕ):ℤ)+1))
      rw [← shift_last] at h1
      have h2 := mul_dvd_mul_right hr (T-1)
      rw [← shift_first] at h2
      convert dvd_sub h2 h1 using 1
      rw [Nat.factorial_succ]
      push_cast
      ring

theorem shiftProduct_le {T Z : ℤ} {n : ℕ} (hz : Z ≠ 0)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → T - (i:ℤ) ∣ Z) :
    |shiftProduct T n| ≤ |Z| * ((n-1).factorial : ℤ) := by
  have hf : 0 < ((n-1).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos _
  have h := shiftProduct_dvd hd
  apply Int.le_of_dvd (mul_pos (abs_pos.mpr hz) hf)
  rw [← abs_of_pos hf, ← abs_mul]
  rw [abs_dvd, dvd_abs]
  exact h

private theorem factorial_loss {n : ℕ} (hn : 0 < n) :
    ((n-1).factorial : ℝ) ≤ (n:ℝ)^(n.choose 2) := by
  have h : n-1 ≤ n.choose 2 := by
    obtain _ | n := n
    · omega
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  have hf := Nat.factorial_le_pow (n-1)
  have hm : (n-1).factorial ≤ n^(n.choose 2) := by
    exact hf.trans ((Nat.pow_le_pow_left (Nat.sub_le n 1) _).trans (Nat.pow_le_pow_right hn h))
  exact_mod_cast hm

/-- Any nonzero common multiple has this log lower bound, in particular
the least common multiple. The threshold for each shift is arbitrary. -/
theorem shift_log_lower {T Z : ℤ} {n : ℕ} {u : ℝ} (hn : 0 < n) (hz : Z ≠ 0)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → T - (i:ℤ) ∣ Z)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ n → Real.exp u ≤ (T:ℝ) - i) :
    (n:ℝ) * u - (n.choose 2 : ℝ) * Real.log n ≤ Real.log |(Z:ℝ)| := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hz' : 0 < |(Z:ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hm : Real.exp ((n:ℝ) * u) ≤ |(Z:ℝ)| * (n:ℝ)^(n.choose 2) := by
    calc
      _ = ∏ _i ∈ Finset.range n, Real.exp u := by
        rw [Finset.prod_const, Finset.card_range, Real.exp_nat_mul]
      _ ≤ (shiftProduct T n : ℝ) := by
        unfold shiftProduct
        rw [Int.cast_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simpa using hb (i+1) (by omega) (by omega)
      _ ≤ |(shiftProduct T n : ℝ)| := le_abs_self _
      _ ≤ |(Z:ℝ)| * ((n-1).factorial : ℝ) := by exact_mod_cast shiftProduct_le hz hd
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_loss hn) hz'.le
  have hl := Real.log_le_log (Real.exp_pos _) hm
  rw [Real.log_exp, Real.log_mul hz'.ne' (by positivity), Real.log_pow] at hl
  exact sub_le_iff_le_add.mpr hl

theorem shift_zero {T Z : ℤ} {n : ℕ} {h : ℝ} (hn : 0 < n)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → T - (i:ℤ) ∣ Z)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ n → Real.exp (8*h/9) < (T:ℝ) - i)
    (hz : Real.log (max 1 |(Z:ℝ)|) < (8/9)*(n:ℝ)*h - (n.choose 2 : ℝ) * Real.log n) :
    Z = 0 := by
  by_contra hZ
  have hl := shift_log_lower hn hZ hd (u := 8*h/9) (fun i hi hj => (hb i hi hj).le)
  have hm := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hZ : (Z:ℝ) ≠ 0))
    (le_max_right 1 _)
  linarith only [hl, hm, hz]

#print axioms shift_zero
end Buchi.S5
