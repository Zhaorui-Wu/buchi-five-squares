import GroundCurve

open Polynomial
namespace Buchi.S9

/-- Undo coefficient Frobenius on the survivor curve. Both indeterminates
    are fixed, so the strict total degree bound survives without loss. -/
theorem survivor_root {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (C : k[X][X]) (hc : Prime C) (hl : 0 < C.natDegree)
    (dc : ∀ i ∈ C.support, (C.coeff i).natDegree + i < BuchiS8.R) :
    ∃ F : k[X][X], Prime F ∧ 0 < F.natDegree ∧
      (∀ i ∈ F.support, (F.coeff i).natDegree + i < BuchiS8.R) ∧ groundPower p 21 F = C := by
  let e := Polynomial.mapEquiv (iterateFrobeniusEquiv k p 21)
  refine ⟨C.map e.symm.toRingHom, ?_, ?_, ?_, ?_⟩
  · exact (MulEquiv.prime_iff (Polynomial.mapEquiv e).symm).mpr hc
  · rw [natDegree_map_eq_of_injective (f := e.symm.toRingHom) e.symm.injective]
    exact hl
  · intro i hi
    rw [coeff_map]
    change (Polynomial.map (iterateFrobeniusEquiv k p 21).symm.toRingHom
      (C.coeff i)).natDegree + i < _
    exact (Nat.add_le_add_right natDegree_map_le i).trans_lt (dc i (support_map_subset _ C hi))
  · exact (Polynomial.mapEquiv e).apply_symm_apply C

#print axioms survivor_root
end Buchi.S9
