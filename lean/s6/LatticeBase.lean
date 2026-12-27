import Mathlib

/-! §6: row counts and the two one-sided Riemann sum inequalities. Work in raw
degree units for the telescoping sums and rescale only at the endpoints. -/

namespace Buchi.S6.Lattice

noncomputable section

/-- Primitive of the positive part, vanishing on the negative half-line. -/
def triangle (x : ℝ) : ℝ := max x 0 ^ 2 / 2

def D0 (C X Y : ℝ) : ℝ := triangle (C - X - Y)

def D1 (C L X Y : ℝ) : ℝ := D0 C X Y - D0 C (max X L) Y

def D2 (C L b X h : ℝ) : ℝ :=
  D0 C L h - D0 C (max L (min C ((X + b) / 2))) h

theorem triangle_mono : Monotone triangle := by
  intro a b hab
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ hab) _) (by norm_num)

theorem triangle_scale {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    triangle (x * d) = d ^ 2 * triangle x := by
  unfold triangle
  rw [show max (x * d) 0 = max x 0 * d by rw [max_mul_of_nonneg _ _ hd, zero_mul]]
  ring

private theorem step (x : ℝ) :
    max (x - 1) 0 ≤ triangle x - triangle (x - 1) ∧
      triangle x - triangle (x - 1) ≤ max x 0 := by
  unfold triangle
  rcases le_total 1 x with h | h
  · rw [max_eq_left (show 0 ≤ x - 1 by linarith), max_eq_left (show 0 ≤ x by linarith)]
    constructor <;> nlinarith
  rw [max_eq_right (show x - 1 ≤ 0 by linarith)]
  rcases le_total 0 x with h' | h'
  · rw [max_eq_left h']
    constructor <;> nlinarith
  · rw [max_eq_right h']
    norm_num

/-- The number of nonnegative integers in the closed interval [0, x]. -/
def closedCount (x : ℝ) : ℕ := if 0 ≤ x then ⌊x⌋₊ + 1 else 0

theorem lt_closedCount {n : ℕ} {x : ℝ} :
    n < closedCount x ↔ (n : ℝ) ≤ x := by
  unfold closedCount
  split_ifs with h
  · rw [Nat.lt_succ_iff, Nat.le_floor_iff h]
  · exact iff_of_false (Nat.not_lt_zero _) (fun hx => h ((Nat.cast_nonneg n).trans hx))

theorem closedCount_bounds (x : ℝ) :
    max x 0 ≤ (closedCount x : ℝ) ∧ (closedCount x : ℝ) ≤ max x 0 + 1 := by
  unfold closedCount
  split_ifs with h
  · rw [max_eq_left h, Nat.cast_add, Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one _).le, add_le_add_left (Nat.floor_le h) _⟩
  · rw [max_eq_right (le_of_not_ge h)]
    norm_num

/-- Both left and right sums, at unit mesh, for the same primitive. -/
theorem triangle_sums (w : ℝ) (k : ℕ) :
    (∑ n ∈ Finset.range k, max (w - n - 1) 0) ≤ triangle w - triangle (w - k) ∧
    triangle w - triangle (w - k) ≤ ∑ n ∈ Finset.range k, max (w - n) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, ← sub_sub]
    constructor
    · linarith only [ih.1, (step (w - k)).1]
    · linarith only [ih.2, (step (w - k)).2]

/-- Whole base triangle (both exponents start at zero). -/
def total (C d X Y : ℝ) : ℕ :=
  let w := (C - X - Y) * d
  ∑ n ∈ Finset.range (closedCount w), closedCount (w - n)

theorem total_lower {C d X Y : ℝ} (hd : 0 < d) :
    d ^ 2 * D0 C X Y ≤ (total C d X Y : ℝ) := by
  let w := (C - X - Y) * d
  have he : triangle (w - closedCount w) = 0 := by
    have hw := (le_max_left w 0).trans (closedCount_bounds w).1
    simp [triangle, max_eq_right (sub_nonpos.mpr hw)]
  unfold total D0
  rw [← triangle_scale hd.le, Nat.cast_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun n _ => (closedCount_bounds (w - n)).1)
  simpa only [he, sub_zero] using (triangle_sums w (closedCount w)).2

/-- One possible extra column per row; the zeroth row is charged separately.
All subsequent rows fit under the descending section at the previous mesh cell. -/
theorem rows_upper (w : ℝ) (k : ℕ) (r : ℕ → ℕ)
    (hr : ∀ n < k + 1, (r n : ℝ) ≤ max (w - n) 0 + 1) :
    ((∑ n ∈ Finset.range (k + 1), r n : ℕ) : ℝ) ≤
      triangle w - triangle (w - k) + max w 0 + k + 1 := by
  have ht : (∑ n ∈ Finset.range k, (r (n + 1) : ℝ)) ≤
      ∑ n ∈ Finset.range k, (max (w - n - 1) 0 + 1) := by
    refine Finset.sum_le_sum fun n hn => ?_
    simpa only [Nat.cast_add, Nat.cast_one, ← sub_sub] using
      hr (n + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hn))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ht
  have h0 := hr 0 (Nat.zero_lt_succ k)
  rw [Nat.cast_zero, sub_zero] at h0
  rw [Nat.cast_sum, Finset.sum_range_succ']
  linarith only [h0, ht, (triangle_sums w k).1]

variable {C d X Y L b : ℝ}

/-- A decreasing affine section on [A,B], sampled with spacing 1/d.
The first sample may be strictly to the right of A. -/
theorem section_upper {A B : ℝ} (hd : 1 ≤ d) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hab : A ≤ B) (hlen : B - A ≤ C) (k : ℕ) (r : ℕ → ℕ)
    (hk : ∀ n < k, (n : ℝ) ≤ (B - A) * d)
    (hr : ∀ n < k, (r n : ℝ) ≤ max ((C - A - Y) * d - n) 0 + 1) :
    ((∑ n ∈ Finset.range k, r n : ℕ) : ℝ) ≤
      d ^ 2 * (D0 C A Y - D0 C B Y) + (2 * C + 1) * d := by
  have hd0 : 0 ≤ d := by linarith
  have hc : 0 ≤ C := by linarith
  unfold D0
  rw [mul_sub, ← triangle_scale hd0, ← triangle_scale hd0]
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact add_nonneg (sub_nonneg.mpr (triangle_mono
      (mul_le_mul_of_nonneg_right (by linarith) hd0))) (by positivity)
  | succ k =>
    refine (rows_upper _ k r hr).trans ?_
    have h := hk k (Nat.lt_succ_self k)
    have h1 := triangle_mono (show (C - B - Y) * d ≤ (C - A - Y) * d - k by linarith)
    have h2 : max ((C - A - Y) * d) 0 ≤ C * d :=
      max_le (mul_le_mul_of_nonneg_right (by linarith) hd0) (mul_nonneg hc hd0)
    linarith only [h, h1, h2, mul_le_mul_of_nonneg_right hlen hd0, hd]

/-- One low-degree coefficient list, before any overlap savings. -/
def low (C L d X Y : ℝ) : ℕ :=
  ∑ n ∈ Finset.range ⌈(L - X) * d⌉₊, closedCount ((C - X - Y) * d - n)

theorem low_upper (hd : 1 ≤ d) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 0 ≤ L) (hl : L ≤ C) :
    (low C L d X Y : ℝ) ≤ d ^ 2 * D1 C L X Y + (2 * C + 1) * d := by
  unfold low D1
  refine section_upper hd hX hY (le_max_left _ _) ?_ _ _ ?_ (fun n _ => (closedCount_bounds _).2)
  · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  · intro n hn
    exact (Nat.lt_ceil.mp hn).le.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub (le_max_right X L) le_rfl) (by linarith))

end
end Buchi.S6.Lattice
