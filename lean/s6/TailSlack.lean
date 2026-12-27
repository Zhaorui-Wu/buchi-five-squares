import TailRatio

open Buchi.S6.Lattice
namespace Buchi.S6.Tail
noncomputable section

/-- With the discrete tail bound the lattice mean need only reach 0.000488. -/
theorem gap_reduced (p : ℕ) [Fact p.Prime]
    (hs : (488 / 10^6 : ℝ) * (arrays p).card ≤ signedSum p)
    (hd : ((discarded p).card : ℝ) ≤ 334 / 10^9 * (arrays p).card) :
    (∑ i, lowCount p i) + (∑ i, costCount p i) + (badSet p).ncard <
      (contactSet p).ncard + ∑ i, savedCount p i := by
  apply gap_of_margin
  have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg (mesh p))
  have h2 := mul_le_mul_of_nonneg_left hd (sq_nonneg (mesh p))
  have h3 : 1090 < (488 / 10^6 - 1460 * (334 / 10^9) : ℝ) * mesh p := by
    linarith only [mesh_huge p]
  have h4 := mul_lt_mul_of_pos_right h3 (mul_pos (arrays_pos p) (mesh_pos p))
  linarith only [h1, h2, h4]

theorem mean_sufficient (p : ℕ) [Fact p.Prime]
    (h : (Strips.paperMean - 0.00227) * (arrays p).card ≤ signedSum p) :
    (488 / 10^6 : ℝ) * (arrays p).card ≤ signedSum p := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  linarith only [Strips.paper_mean_lower]

#print axioms gap_reduced
#print axioms mean_sufficient
end
end Buchi.S6.Tail
