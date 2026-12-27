import Mathlib

open Polynomial IntermediateField Module
noncomputable section
namespace Buchi.S4
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- The specialization of a primitive irreducible polynomial at a transcendental
element is irreducible over the simple intermediate field it generates. -/
theorem projectionGauss {z : Ω} (hz : Transcendental k z) {p : k[X][X]}
    (hp : Irreducible p) (hpos : p.natDegree ≠ 0) :
    Irreducible (p.map (aeval (AdjoinSimple.gen k z)).toRingHom) := by
  let e := (RatFunc.algEquivOfTranscendental z hz).toRingEquiv
  have hg : Irreducible (p.map (algebraMap k[X] (RatFunc k))) :=
    (hp.isPrimitive hpos).irreducible_iff_irreducible_map_fraction_map.mp hp
  have hm := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr hg
  change Irreducible ((p.map (algebraMap k[X] (RatFunc k))).map e.toRingHom) at hm
  rw [Polynomial.map_map] at hm
  have hf : e.toRingHom.comp (algebraMap k[X] (RatFunc k)) =
      (aeval (AdjoinSimple.gen k z)).toRingHom :=
    RingHom.ext fun r => RatFunc.algEquivOfTranscendental_algebraMap z hz r
  rwa [hf] at hm

/-- Eliminating one coordinate in an irreducible equation with unit leading
coefficient over k[z] gives the full field degree. The projection is
automatically nonconstant. -/
theorem projectionRank {x z : Ω} (hx : Transcendental k x)
    {p : k[X][X]} (hi : Irreducible p) (hu : IsUnit p.leadingCoeff)
    (hr : p.eval₂ (aeval z).toRingHom x = 0)
    (hgen : (k⟮z⟯)⟮x⟯ = ⊤) :
    Transcendental k z ∧ finrank k⟮z⟯ Ω = p.natDegree := by
  let φ : k[X] →+* k⟮z⟯ := (aeval (AdjoinSimple.gen k z)).toRingHom
  have he : (algebraMap k⟮z⟯ Ω).comp φ = (aeval z).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ, ← IsScalarTower.algebraMap_apply]
    · simp [φ]
  have hroot : aeval x (p.map φ) = 0 := by rw [aeval_def, eval₂_map, he, hr]
  have hpn : p.map φ ≠ 0 := by
    intro h
    have hh := (hu.map φ).ne_zero
    rw [← coeff_natDegree, ← coeff_map, h, coeff_zero] at hh
    exact hh rfl
  have halg : IsAlgebraic k⟮z⟯ x := ⟨_, hpn, hroot⟩
  have hz : Transcendental k z := by
    intro h
    have : FiniteDimensional k k⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    exact hx (halg.restrictScalars k)
  have hd : (p.map φ).natDegree = p.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (hu.map φ).ne_zero
  have hpos : p.natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero (hd.trans h)
    rw [h0, aeval_C] at hroot
    exact hpn (h0.trans (by rw [(map_eq_zero _).mp hroot, map_zero]))
  have hmin := minpoly.eq_of_irreducible (projectionGauss hz hi hpos) hroot
  have hdeg := adjoin.finrank halg.isIntegral
  rw [hgen, IntermediateField.finrank_top', ← hmin, natDegree_mul_C
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hpn)), hd] at hdeg
  exact ⟨hz,hdeg⟩
#print axioms projectionRank
end Buchi.S4
