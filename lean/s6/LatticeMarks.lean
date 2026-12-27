import LatticeLow
import ContactMarks

open Arithmetic.WittCoordinateVanishing.Buchi06
open MvPolynomial

namespace Buchi.S6.Lattice
noncomputable section

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]

theorem lowTest_rank (i : Fin 5)
    (h : ∀ f ∈ contactSpace k p, lowChange k p i f ∈ contactSpace k p) :
    codim (contactKernels p (lowTest k p) i) ≤ lowCount p i := by
  refine low_rank p _ i ?_
  intro f hf a ha
  rw [mem_support_iff, lowTest, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    keepBelow_coeff] at ha
  split_ifs at ha with hcut
  · have hm := h f hf
    rw [contactSpace, mem_restrictSupport_iff] at hm
    exact ⟨hm (mem_support_iff.mpr ha), (low_threshold p _).mp hcut⟩
  · exact False.elim (ha rfl)

omit [Fact p.Prime] in
theorem square_threshold (r : ℕ) :
    r < squareOrder p ↔ (r : ℝ) < 0.801880 * 27 * mesh p := by
  have h : r < squareOrder p ↔ 1000000 * r < 801880 * BuchiS8.A * p ^ 21 := by
    unfold squareOrder
    omega
  have h' : 1000000 * r < 801880 * BuchiS8.A * p ^ 21 ↔
      1000000 * (r : ℝ) < 801880 * (BuchiS8.A : ℝ) * (p : ℝ) ^ 21 := by norm_cast
  rw [h, h', mesh]
  constructor <;> intro hr <;> linarith

#print axioms lowTest_rank
end
end Buchi.S6.Lattice
