import MeanDefs

namespace Buchi.S6.Mean
open Buchi.S6.Lattice

theorem joint_symm (x y : ℝ) : Strips.jointCDF x y = Strips.jointCDF y x := by
  unfold Strips.jointCDF
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp only [Strips.kernel, add_comm]

/-- At x=54 every term with positive first index vanishes. -/
theorem joint_marginal {y : ℝ} (hy : 0 ≤ y) :
    Strips.jointCDF 54 y = Strips.marginalCDF y := by
  rw [← sub_eq_zero, Strips.marginal_cancel]
  refine Finset.sum_eq_zero fun i _ => ?_
  suffices ∀ j, Strips.offAxis i j 54 y = 0 by simp [this]
  intro j
  by_cases hi : i = 0
  · simp [Strips.offAxis, hi]
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have h : 1 - ((i:ℝ)*54 + (j:ℝ)*y)/43 ≤ 0 := by
    linarith only [hi', mul_nonneg (Nat.cast_nonneg j) hy]
  simp [Strips.offAxis, hi, Strips.kernel, max_eq_right h]

theorem side_eq (p : ℕ) [Fact p.Prime] (x y : ℝ) :
    empSide (arrays p) (X p) (Y p) x y =
      emp (arrays p) (X p) (Y p) 54 y - emp (arrays p) (X p) (Y p) x y := by
  rw [empSide, emp, emp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : 0 ≤ (54 - X p a - Y p a) * mesh p := by
    rw [← normalized]
    exact sub_nonneg.mpr (by exact_mod_cast ((mem_arrays p a).mp ha).1.1)
  have hX : X p a ≤ 54 := by
    linarith only [nonneg_of_mul_nonneg_left h (mesh_pos p), Y_nonneg p a]
  rcases lt_or_ge x (X p a) with hlt | hle
  · simp [side, step, hX, hlt, hlt.not_ge]
  · simp [side, step, hX, hle, hle.not_gt]

theorem side_bound (p : ℕ) [Fact p.Prime]
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |emp (arrays p) (X p) (Y p) x y - (arrays p).card * Strips.jointCDF x y| ≤
        (arrays p).card / (10:ℝ)^16)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |empSide (arrays p) (X p) (Y p) x y -
      (arrays p).card * (Strips.marginalCDF y - Strips.jointCDF x y)| ≤
        (arrays p).card / (10:ℝ)^15 := by
  rw [side_eq, ← joint_marginal hy, mul_sub, sub_sub_sub_comm]
  have h1 := abs_le.mp (h 54 y (by norm_num) hy)
  have h2 := abs_le.mp (h x y hx hy)
  apply abs_le.mpr
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, arrays_pos p]

#print axioms side_bound
#print axioms joint_symm
end Buchi.S6.Mean
