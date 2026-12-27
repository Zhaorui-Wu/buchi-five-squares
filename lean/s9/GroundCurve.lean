import FirstFinite

open Polynomial
namespace Buchi.S9
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Frobenius on the ground field acts by an automorphism on the plane,
fixing both variables. Thus the curve remains prime and nonvertical. -/
theorem ground_curve [PerfectRing k p] (F : k[X][X]) (hl : 0 < F.natDegree)
    (hf : Prime F) :
    Prime (groundPower p 21 F) ∧ 0 < (groundPower p 21 F).natDegree := by
  let e := Polynomial.mapEquiv (iterateFrobeniusEquiv k p 21)
  constructor
  · exact (MulEquiv.prime_iff (Polynomial.mapEquiv e)).mpr hf
  · change 0 < (F.map e.toRingHom).natDegree
    rw [natDegree_map_eq_of_injective (f := e.toRingHom) e.injective]
    exact hl

/-- The ordinary degree bound needs no perfection hypothesis. -/
theorem ground_curve_deg (F : k[X][X]) {R : ℕ}
    (df : ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ R) :
    ∀ i ∈ (groundPower p 21 F).support,
      ((groundPower p 21 F).coeff i).natDegree + i ≤ R := by
  intro i hi
  rw [groundPower, coeff_map, coe_mapRingHom]
  exact (Nat.add_le_add_right natDegree_map_le i).trans
    (df i (support_map_subset _ F hi))

#print axioms ground_curve
#print axioms ground_curve_deg
end Buchi.S9
