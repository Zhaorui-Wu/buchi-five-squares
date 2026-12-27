import LatticeBase

namespace Buchi.S6.Lattice

/-- Uniform cost of discarding one positive-slot array in the final energy cut. -/
theorem total_upper {d X Y : ℝ} (hd : 100 ≤ d) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (total 54 d X Y : ℝ) ≤ 1460 * d ^ 2 := by
  have hw : (54 - X - Y) * d ≤ (54 - 0 - 0) * d :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  unfold total
  refine le_trans (section_upper (C := 54) (A := 0) (B := 54) (Y := 0)
    (show 1 ≤ d by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ _ ?_ ?_) ?_
  · intro n hn
    simpa using (lt_closedCount.mp hn).trans hw
  · intro n _
    exact (closedCount_bounds _).2.trans
      (add_le_add_left (max_le_max_right _ (sub_le_sub hw le_rfl)) _)
  · norm_num [D0, triangle]
    nlinarith

#print axioms total_upper
end Buchi.S6.Lattice
