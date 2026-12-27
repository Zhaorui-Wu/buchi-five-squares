import TailRatio
import TailGrid
import TailBoxes
import TailCuts
import TailCoords

open Buchi.S6.Lattice

namespace Buchi.S6.Tail
noncomputable section

/-- The §6 energy cut, directly on the finite exponent arrays. The second
vector occupies the first 21 coordinates in the divider count. -/
theorem actual (p : ℕ) [Fact p.Prime] :
    ((discarded p).card : ℝ) ≤ 334 / 10^9 * (arrays p).card := by
  have hc := indexed_card unpack unpack_inj unpack_surj
  have ca := hc (arrays p) (fun a h => ((arrays_iff p a).mp h).1)
  have cb := hc (discarded p)
    (fun a h => ((arrays_iff p a).mp ((mem_discarded p a).mp h).1).1)
  obtain ⟨hn,hl,h1,h2⟩ := thresholds p (wgt p) (wgt_le p)
  rw [← ca, ← cb]
  apply ratio _ _ _ _ _ hn hl h1 h2
  refine (Nat.mul_le_mul_right _ (dots_lower _)).trans
    (le_trans ?_ (Nat.mul_le_mul_right _ (heavy_upper (size p + ∑ i, wgt p i) (threshold p))))
  apply boxes _ (wgt_pos p)
  · intro v hv
    rw [indexed_iff, arrays_iff]
    rw [wgt_sum] at hv
    exact ⟨unpack_blank v, hv⟩
  · intro v hv
    rw [indexed_iff, mem_discarded, arrays_iff] at hv
    rw [wgt_sum, wgt_front]
    exact ⟨hv.1.2, spill_gt p _ hv.2⟩

theorem tail_proved (p : ℕ) [Fact p.Prime] :
    ((discarded p).card : ℝ) ≤ Strips.lostFraction * (arrays p).card :=
  (actual p).trans (mul_le_mul_of_nonneg_right improved.2 (Nat.cast_nonneg _))

#print axioms actual
#print axioms tail_proved
end
end Buchi.S6.Tail
