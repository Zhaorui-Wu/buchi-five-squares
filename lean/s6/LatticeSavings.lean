import Mathlib

namespace Buchi.S6.Lattice
noncomputable section

/-- Continuous per-block saving in (6.2). -/
def savingRate (C L Y : ℝ) (i : ℕ) : ℝ :=
  min (i * max (L - Y) 0) (max (C - L - Y) 0)

/-- Include the zero saving at the first mark to match the five-stage sum. -/
def S (C L X Y : ℝ) : ℝ :=
  max (L - X) 0 * ∑ i : Fin 5, savingRate C L Y i.val

/-- For fixed positive slots and base U exponent k the block has
floor((C-X-Y)d-k)+1 columns and i lists of ceil((L-Y)d) rows.
If Y ≥ L, its contribution is zero. -/
def stageSavings (C L d X Y : ℝ) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ⌈(L - X) * d⌉₊,
    min (⌊(C - X - Y) * d - k⌋₊ + 1) (i * ⌈(L - Y) * d⌉₊)

def savings (C L d X Y : ℝ) : ℕ :=
  ∑ i : Fin 5, stageSavings C L d X Y i.val

variable {C L d X Y : ℝ}

/-- Every requested target order is allowed by the total degree cutoff. -/
theorem saving_row_allowed (hd : 0 < d) (hC : 2 * L ≤ C) {k r : ℕ}
    (hk : k < ⌈(L - X) * d⌉₊) (hr : r < ⌈(L - Y) * d⌉₊) :
    (r : ℝ) < (C - X - Y) * d - k := by
  linarith [Nat.lt_ceil.mp hk, Nat.lt_ceil.mp hr, mul_le_mul_of_nonneg_right hC hd.le]

private theorem clipped_ceil (hd : 0 < d) (a : ℝ) :
    max a 0 * d ≤ (⌈a * d⌉₊ : ℝ) := by
  rw [max_mul_of_nonneg _ _ hd.le, zero_mul]
  exact max_le (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem block_saving_lower (hd : 0 < d) (i : ℕ) {k : ℕ}
    (hk : k < ⌈(L - X) * d⌉₊) :
    d * savingRate C L Y i ≤
      (min (⌊(C - X - Y) * d - k⌋₊ + 1) (i * ⌈(L - Y) * d⌉₊) : ℕ) := by
  push_cast
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans ?_
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
    refine max_le ?_ (by positivity)
    linarith [Nat.lt_ceil.mp hk, Nat.lt_floor_add_one ((C - X - Y) * d - k)]
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le).trans ?_
    rw [mul_comm d, mul_assoc]
    exact mul_le_mul_of_nonneg_left (clipped_ceil hd _) (Nat.cast_nonneg _)

theorem stage_savings_lower (hd : 0 < d) (i : ℕ) :
    d ^ 2 * (max (L - X) 0 * savingRate C L Y i) ≤
      (stageSavings C L d X Y i : ℝ) := by
  have h : 0 ≤ savingRate C L Y i := by
    unfold savingRate
    exact le_min (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (le_max_right _ _)
  calc
    _ = max (L - X) 0 * d * (d * savingRate C L Y i) := by ring
    _ ≤ (⌈(L - X) * d⌉₊ : ℝ) * (d * savingRate C L Y i) :=
      mul_le_mul_of_nonneg_right (clipped_ceil hd _) (mul_nonneg hd.le h)
    _ = ∑ _k ∈ Finset.range ⌈(L - X) * d⌉₊, d * savingRate C L Y i := by simp
    _ ≤ _ := by
      rw [stageSavings, Nat.cast_sum]
      exact Finset.sum_le_sum fun _ hk => block_saving_lower hd i (Finset.mem_range.mp hk)

/-- Equation (6.2), with no error term from lattice rounding. -/
theorem savings_lower (hd : 0 < d) :
    d ^ 2 * S C L X Y ≤ (savings C L d X Y : ℝ) := by
  rw [S, savings, Finset.mul_sum, Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => stage_savings_lower hd i.val

#print axioms savings_lower
end
end Buchi.S6.Lattice
