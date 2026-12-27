import GenusZeroParameter

/-! Degrees of the reduced coordinates of a genus-zero parametrization. -/
open AlgebraicFunctionFields.V IntermediateField Polynomial Module
namespace Buchi.S3
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {x t : F}

/-- Transport the field degree through any geometric rational parametrization.
    The numerator and denominator here are the canonical coprime pair. -/
theorem genusZeroDegreeEquiv (e : F ≃ₐ[k] RatFunc k) (et : e t = RatFunc.X) (x : F) :
    x * aeval t (e x).denom = aeval t (e x).num ∧
    max (e x).num.natDegree (e x).denom.natDegree = finrank k⟮x⟯ F := by
  constructor
  · apply e.injective
    rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, et,
      RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero (e x).denom_ne_zero)).mp
      (e x).num_div_denom.symm
  · have h : finrank k⟮x⟯ F = finrank ((k⟮x⟯).map e.toAlgHom) (RatFunc k) :=
      Algebra.finrank_eq_of_equiv_equiv ((k⟮x⟯).equivMap e.toAlgHom).toRingEquiv
        e.toRingEquiv rfl
    rw [adjoin_map, Set.image_singleton] at h
    exact (e x).finrank_eq_max_natDegree.symm.trans h.symm

theorem genusZeroDegreeExact (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : F) :
    ∃ p q : k[X], q ≠ 0 ∧ x * aeval t q = aeval t p ∧
      max p.natDegree q.natDegree = finrank k⟮x⟯ F ∧ IsCoprime p q := by
  let e : RatFunc k ≃ₐ[k] F :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have he : e.symm t = RatFunc.X :=
    e.symm_apply_eq.mpr (RatFunc.algEquivOfTranscendental_X t ht).symm
  obtain ⟨h,hdeg⟩ := genusZeroDegreeEquiv e.symm he x
  exact ⟨_,_,(e.symm x).denom_ne_zero,h,hdeg,(e.symm x).isCoprime_num_denom⟩

theorem genusZeroDegree (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤)
    (_hx : Transcendental k x) :
    ∃ p q : k[X], q ≠ 0 ∧ x * aeval t q = aeval t p ∧
      q.natDegree ≤ finrank k⟮x⟯ F ∧ p.natDegree ≤ finrank k⟮x⟯ F := by
  obtain ⟨p,q,hq,h,hdeg,_⟩ := genusZeroDegreeExact ht htop x
  exact ⟨p,q,hq,h,(le_max_right _ _).trans_eq hdeg,(le_max_left _ _).trans_eq hdeg⟩

/-- Specialize to the actual one-pole parameter selected by Riemann–Roch. -/
theorem genusZeroDegreeAt [IsAlgClosed k] [submoduleInProof_4 k F]
    (P : valuationSubringInProof k F) (hg : genusImpl k F = 0) (x : F) :
    let e := genusZeroEquiv P hg
    let t := e.symm RatFunc.X
    x * aeval t (e x).denom = aeval t (e x).num ∧
      max (e x).num.natDegree (e x).denom.natDegree = finrank k⟮x⟯ F :=
  genusZeroDegreeEquiv (genusZeroEquiv P hg) ((genusZeroEquiv P hg).apply_symm_apply _) x

#print axioms genusZeroDegree
#print axioms genusZeroDegreeAt
end
end Buchi.S3
