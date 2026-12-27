import ProjectBaseRelation

open Polynomial IntermediateField
namespace Buchi.S2.baseEquation

/-- A generic equation survives any embedding, in particular passage from
the component domain to its fraction field. -/
theorem map {R S : Type} [CommRing R] [CommRing S] {u v : R} {d : ℕ}
    (h : baseEquation u v d) (f : R →+* S) (hf : Function.Injective f) :
    baseEquation (f u) (f v) d := by
  obtain ⟨hu,p,hp,hd,hz,hc⟩ := h
  have he (q : Polynomial ℤ) : aeval (f u) q = f (aeval u q) :=
    aeval_algHom_apply f.toIntAlgHom u q
  refine ⟨?_,p.map f,(Polynomial.map_ne_zero_iff hf).mpr hp,natDegree_map_le.trans hd,?_,?_⟩
  · apply transcendental_iff.mpr
    intro q hq
    apply transcendental_iff.mp hu q
    exact hf ((he q).symm.trans (hq.trans (map_zero f).symm))
  · rw [eval_map,eval₂_at_apply,hz,map_zero]
  · intro i
    obtain ⟨q,hq⟩ := hc i
    exact ⟨q,by rw [he,hq,coeff_map]⟩

variable {E : Type} [Field E] [CharZero E] {u v : E} {d : ℕ}

/-- Descend the coefficient field from E to ℚ(u) without changing degree. -/
theorem overAdjoin (h : baseEquation u v d) :
    ∃ p : Polynomial ℚ⟮u⟯, p ≠ 0 ∧ p.natDegree ≤ d ∧ aeval v p = 0 := by
  obtain ⟨_,p,hp,hd,hz,hc⟩ := h
  have hl : p ∈ lifts (algebraMap ℚ⟮u⟯ E) := by
    apply (lifts_iff_coeff_lifts p).mpr
    intro i
    obtain ⟨q,hq⟩ := hc i
    let w : ℚ⟮u⟯ := AdjoinSimple.gen ℚ u
    exact ⟨aeval w q,(aeval_algebraMap_apply E w q).symm.trans hq⟩
  obtain ⟨g,hg,he⟩ := exists_natDegree_eq_of_mem_lifts hl
  refine ⟨g,?_,he.le.trans hd,?_⟩
  · intro h
    exact hp (by rw [← hg,h,Polynomial.map_zero])
  · rw [← hg,eval_map] at hz
    exact hz

theorem minpoly_le (h : baseEquation u v d) :
    IsIntegral ℚ⟮u⟯ v ∧ (minpoly ℚ⟮u⟯ v).natDegree ≤ d := by
  obtain ⟨p,hp,hd,hz⟩ := h.overAdjoin
  exact ⟨IsAlgebraic.isIntegral ⟨p,hp,hz⟩,
    (natDegree_le_of_dvd (minpoly.dvd _ _ hz) hp).trans hd⟩

#print axioms Buchi.S2.baseEquation.map
#print axioms minpoly_le
end Buchi.S2.baseEquation
