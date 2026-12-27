import ContactEnergy
import ContactBidegree
import LatticeCost

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6

/-- The actual image of the square test on the low kernel lies in the
candidate coefficient space. No converse or surjectivity is needed. -/
theorem squareTest_mem (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : Fin 5) (f : MvPolynomial XY k) (hf : f ∈ contactSpace k p)
    (hl : lowTest k p i f = 0) : squareTest k p i f ∈ Lattice.offendingSpace p k := by
  have hlow := (lowTest_zero k p i f).mp hl
  obtain ⟨hd,he⟩ := (contact_mem k p _).mp (lowChange_mem k p i f hf)
  have hs := square_energy p (lowChange k p i f) _ he
  rw [Lattice.offendingSpace, mem_restrictSupport_iff]
  intro b hb
  have hne := mem_support_iff.mp (show b ∈ (squareTest k p i f).support from hb)
  change (keepBelow k (fun a => a baseG) (squareOrder p) (squareChange k p i f)).coeff b ≠ 0 at hne
  rw [← squareChange_comp, keepBelow_coeff] at hne
  by_cases hbase : b baseG < squareOrder p
  · rw [ite_eq_left hbase] at hne
    have hb' := mem_support_iff.mpr hne
    obtain ⟨a,ha,hx,hy⟩ := square_support k p _ b hb'
    refine ⟨hs b hb', hbase, _, hlow a ha, hx, ?_⟩
    rw [hy, ← Lattice.weight_split]
    exact hd a ha
  · exact (hne (ite_eq_right hbase)).elim

end Buchi.S6
