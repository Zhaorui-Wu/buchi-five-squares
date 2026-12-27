import Mathlib

namespace Buchi.S6.Lattice
noncomputable section

def Astar (L b Y : ℝ) : ℝ := max ((Y + b) / 2 - max Y L) 0

def H (L b Y : ℝ) (i : ℕ) : ℝ := Y + 4 * max (L - Y) 0 + i * Astar L b Y

/-- Actual length of the free V₀ column interval, including the endpoint. -/
def contactColumns (C d Y t : ℝ) : ℕ :=
  if 0 ≤ (C - t - Y) * d then ⌊(C - t - Y) * d⌋₊ + 1 else 0

/-- Strict order cutoffs before capping at the number of columns. -/
def ordinaryOrders (L d Y : ℝ) : ℕ := ⌈(L - Y) * d⌉₊

def priorOrders (L b d Y : ℝ) : ℕ :=
  max (ordinaryOrders L d Y) ⌈(b - Y) * d / 2⌉₊

/-- Remaining columns after the four Hermite lists at contact i. -/
def contactRow (C L b d Y t : ℝ) (i : ℕ) : ℕ :=
  contactColumns C d Y t - ((4 - i) * ordinaryOrders L d Y + i * priorOrders L b d Y)

variable {C L b d Y t : ℝ} {i : ℕ}

theorem H_nonneg (hY : 0 ≤ Y) (i : ℕ) : 0 ≤ H L b Y i := by
  unfold H Astar
  positivity

theorem lt_contactColumns {r : ℕ} :
    r < contactColumns C d Y t ↔ (r : ℝ) ≤ (C - t - Y) * d := by
  unfold contactColumns
  split_ifs with h
  · rw [Nat.lt_succ_iff, Nat.le_floor_iff h]
  · exact iff_of_false (Nat.not_lt_zero _) (not_le.mpr ((lt_of_not_ge h).trans_le (Nat.cast_nonneg _)))

/-- At an earlier center, the extra orders are precisely those still visible
after squaring, excluding the orders already tested by the ordinary list. -/
theorem lt_priorOrders {r : ℕ} :
    r < priorOrders L b d Y ↔
      (r : ℝ) < (L - Y) * d ∨ ((L - Y) * d ≤ r ∧ 2 * (r : ℝ) + Y * d < b * d) := by
  rw [priorOrders, ordinaryOrders, lt_max_iff, Nat.lt_ceil, Nat.lt_ceil]
  by_cases hr : (r : ℝ) < (L - Y) * d
  · simp [hr]
  · simp only [hr, false_or, le_of_not_gt hr, true_and]
    constructor <;> intro h <;> linarith

/-- Capping each multiplicity first, then subtracting the Hermite rank,
is exactly the uncapped natural subtraction in contactRow. -/
theorem contactRow_eq_capped (hi : i ≤ 4) :
    contactRow C L b d Y t i =
      let a := contactColumns C d Y t
      a - min a ((4 - i) * min a (ordinaryOrders L d Y) +
        i * min a (priorOrders L b d Y)) := by
  dsimp only [contactRow]
  interval_cases i <;> omega

theorem ordinaryOrders_lower (hd : 0 < d) :
    d * max (L - Y) 0 ≤ (ordinaryOrders L d Y : ℝ) := by
  rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_comm d]
  exact max_le (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem priorOrders_lower (hd : 0 < d) :
    d * (max (L - Y) 0 + Astar L b Y) ≤ (priorOrders L b d Y : ℝ) := by
  have ho : d * max (L - Y) 0 ≤ (priorOrders L b d Y : ℝ) :=
    (ordinaryOrders_lower hd).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hp : (b - Y) * d / 2 ≤ (priorOrders L b d Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h : max Y L = Y + max (L - Y) 0 := by
    rcases le_total Y L with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [Astar, h]
  rcases max_choice ((Y + b) / 2 - (Y + max (L - Y) 0)) 0 with he | he <;>
    rw [he] <;> linarith

theorem orders_lower (hd : 0 < d) (hi : i ≤ 4) :
    d * (H L b Y i - Y) ≤
      (((4 - i) * ordinaryOrders L d Y + i * priorOrders L b d Y : ℕ) : ℝ) := by
  have ho := mul_le_mul_of_nonneg_left (ordinaryOrders_lower (L := L) (Y := Y) hd)
    (Nat.cast_nonneg (α := ℝ) (4 - i))
  have hp := mul_le_mul_of_nonneg_left (priorOrders_lower (L := L) (b := b) (Y := Y) hd)
    (Nat.cast_nonneg (α := ℝ) i)
  rw [H, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (add_le_add ho hp)
  rw [Nat.cast_sub hi]
  push_cast
  ring

/-- The one-point rounding allowance in the contact section of (6.3). -/
theorem contact_row (hd : 0 < d) (hi : i ≤ 4) :
    (contactRow C L b d Y t i : ℝ) ≤ d * max (C - t - H L b Y i) 0 + 1 := by
  have hn : 0 ≤ d * max (C - t - H L b Y i) 0 + 1 := by positivity
  unfold contactRow
  by_cases hr : (4 - i) * ordinaryOrders L d Y + i * priorOrders L b d Y ≤ contactColumns C d Y t
  · rw [Nat.cast_sub hr]
    have hm := mul_le_mul_of_nonneg_left (le_max_left (C - t - H L b Y i) 0) hd.le
    have hl := orders_lower (L := L) (b := b) (Y := Y) hd hi
    unfold contactColumns
    split_ifs with h
    · rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le h]
    · rw [Nat.cast_zero]
      exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans hn
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hr), Nat.cast_zero]
    exact hn

#print axioms contact_row
#print axioms contactRow_eq_capped
end
end Buchi.S6.Lattice
