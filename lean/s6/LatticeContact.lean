import LatticeBase
import LatticeRank

namespace Buchi.S6.Lattice
noncomputable section

/-- Offending half-degrees are integers in raw units. Keep the closed total
degree cutoff and the strict base cutoff, dropping only the lower bound X/2. -/
def contactLength (C L b d X : ℝ) : ℕ :=
  min (closedCount (C * d)) ⌈((X + b) / 2) * d⌉₊ - ⌈L * d⌉₊

def halfDegree (L d : ℝ) (n : ℕ) : ℝ := ((⌈L * d⌉₊ : ℝ) + n) / d

def contactCost (C L b d X Y : ℝ) (i : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (contactLength C L b d X),
    contactRow C L b d Y (halfDegree L d n) i

variable {C L b d X Y : ℝ} {i : ℕ}

theorem lt_contactLength {n : ℕ} : n < contactLength C L b d X ↔
    (⌈L * d⌉₊ : ℝ) + n ≤ C * d ∧ (⌈L * d⌉₊ : ℝ) + n < ((X + b) / 2) * d := by
  rw [contactLength, Nat.lt_sub_iff_add_lt, add_comm n, lt_min_iff, lt_closedCount,
    Nat.lt_ceil, Nat.cast_add]

/-- Every admissible even full degree 2k occurs in our list. -/
theorem halfDegree_mem {k : ℕ} (hd : 0 < d)
    (hl : L * d ≤ k) (hc : (k : ℝ) ≤ C * d)
    (he : 2 * (k : ℝ) - X * d < b * d) :
    ∃ n < contactLength C L b d X, halfDegree L d n * d = k := by
  have hk : ⌈L * d⌉₊ ≤ k := Nat.ceil_le.mpr hl
  have hsum : (⌈L * d⌉₊ : ℝ) + (↑(k - ⌈L * d⌉₊) : ℝ) = k := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hk]
  refine ⟨k - ⌈L * d⌉₊, ?_, ?_⟩
  · rw [lt_contactLength, hsum]
    exact ⟨hc, by linarith⟩
  · rw [halfDegree, hsum, div_mul_cancel₀ _ hd.ne']

theorem contact_upper (hd : 1 ≤ d) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (hl : L ≤ C) (hi : i ≤ 4) :
    (contactCost C L b d X Y i : ℝ) ≤
      d ^ 2 * D2 C L b X (H L b Y i) + (2 * C + 1) * d := by
  have hd0 : 0 < d := by linarith
  have hstart := Nat.le_ceil (L * d)
  unfold contactCost D2
  refine section_upper hd hL (H_nonneg hY i) (le_max_left _ _) ?_ _ _ ?_ ?_
  · exact sub_le_iff_le_add.mpr
      (max_le (by linarith) ((min_le_left _ _).trans (by linarith)))
  · intro n hn
    obtain ⟨h₁, h₂⟩ := lt_contactLength.mp hn
    rw [sub_mul, max_mul_of_nonneg _ _ hd0.le, min_mul_of_nonneg _ _ hd0.le]
    exact le_sub_iff_add_le.mpr (le_max_of_le_right (le_min (by linarith) (by linarith)))
  · intro n _
    refine (contact_row hd0 hi).trans ?_
    rw [mul_max_of_nonneg _ _ hd0.le, mul_zero]
    refine add_le_add_left (max_le_max_right 0 ?_) _
    have hdeg : halfDegree L d n * d = (⌈L * d⌉₊ : ℝ) + n :=
      div_mul_cancel₀ _ hd0.ne'
    linarith

#print axioms contact_upper
end
end Buchi.S6.Lattice
