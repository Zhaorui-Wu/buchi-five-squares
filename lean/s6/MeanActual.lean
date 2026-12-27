import MeanCount
import MeanCompare
import MeanSide
import MeanStabilityEmp

open Buchi.S6.Tail Buchi.S6.Lattice
namespace Buchi.S6.Mean
noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- The empirical two-coordinate distribution for the actual array set.
The first block of the gap encoding controls Y, the second controls X. -/
theorem empirical_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |emp (arrays p) (X p) (Y p) x y - (arrays p).card * Strips.jointCDF x y| ≤
      (arrays p).card / (10:ℝ)^16 := by
  obtain ⟨ha,hb⟩ := grid_size p
  obtain ⟨hl,hu⟩ := grid_box p ⌊y*mesh p⌋₊ ⌊x*mesh p⌋₊
  have h := compare_grid p y x hy hx (arrays p).card (selectGrid p ⌊y*mesh p⌋₊ ⌊x*mesh p⌋₊).card
    (fibres p).card (fibres_pos p) ha hb hl hu
  rw [select_emp p x y hx hy, joint_symm y x] at h
  exact h

theorem actual_mean :
    (488 / 10^6 : ℝ) * (arrays p).card ≤ signedSum p :=
  signed_mean p (empirical_bound p) (side_bound p (empirical_bound p))

#print axioms empirical_bound
#print axioms actual_mean
end
end Buchi.S6.Mean
