import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero

/-! The geometric parameter of a genus-zero function field with a
    prescribed place at infinity. No descent to the rationals is used. -/
open AlgebraicFunctionFields.V IntermediateField Module
namespace Buchi.S3
noncomputable section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

/-- Riemann–Roch gives a nonconstant member of L(q); its only pole
    is simple, so its generated field has index one. -/
theorem genusZeroGenerator (q : valuationSubringInProof k F) (hg : genusImpl k F = 0) :
    ∃ t : F, q.valuationIdentity t = -1 ∧
      (∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity t) ∧
      Transcendental k t ∧ k⟮t⟯ = ⊤ := by
  let D := mvPolynomialEqAeval q
  have hd : D.degree = 1 := Finsupp.degree_single _ _
  have hn : ¬ pImpl D ≤ pImpl (0 : Dv k F) := by
    intro h
    have hi : canonicalHeights_2 D ≤ canonicalHeights_2 (0 : Dv k F) :=
      Submodule.finrank_mono h
    rw [canonicalHeightsEqOne_2] at hi
    have := degreeLeGenus D
    omega
  obtain ⟨t,ht,ht₀⟩ := Set.not_subset.mp hn
  have hp : q.valuationIdentity t = -1 := by
    apply valuationIdentityIdentity_10
    have hx : t ∉ pImpl (D - mvPolynomialEqAeval q) := by
      simpa [D] using ht₀
    exact (withZeroIdentity_2 ht hx).trans (by rw [show D = _ from rfl, Finsupp.single_eq_same])
  have hr (P : valuationSubringInProof k F) (hne : P ≠ q) : 0 ≤ P.valuationIdentity t := by
    apply (P.vAddIffValuation _).mpr
    simpa [D,mvPolynomialEqAeval,hne] using withZeroIff.mp ht P
  have htr : Transcendental k t := by
    apply transcendentalIffRange.mpr
    rintro ⟨c,rfl⟩
    rw [q.algebraMapEqZero] at hp
    omega
  have hdiv : (natDegreeBound k t)⁻ = D := by
    ext P
    change (natDegreeBound k t P)⁻ = Finsupp.single q 1 P
    rw [valuationIdentityIdentity_3]
    by_cases he : P = q
    · subst P
      simp [hp]
    · rw [Finsupp.single_eq_of_ne he, negPart_eq_zero.mpr (hr P he)]
  have he := degreeEqFinrank htr
  rw [hdiv,hd] at he
  exact ⟨t,hp,hr,htr,finrank_eq_one_iff_eq_top.mp (by exact_mod_cast he.symm)⟩

/-- The parameter is sent to the standard rational-function variable. -/
theorem genusZeroParameter (q : valuationSubringInProof k F) (hg : genusImpl k F = 0) :
    ∃ t : F, q.valuationIdentity t = -1 ∧
      (∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity t) ∧
      Transcendental k t ∧ k⟮t⟯ = ⊤ ∧ ∃ e : F ≃ₐ[k] RatFunc k, e t = RatFunc.X := by
  obtain ⟨t,hp,hr,htr,hgen⟩ := genusZeroGenerator q hg
  let e : RatFunc k ≃ₐ[k] F :=
    (RatFunc.algEquivOfTranscendental t htr).trans
      ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  exact ⟨t,hp,hr,htr,hgen,e.symm,e.symm_apply_eq.mpr
    (RatFunc.algEquivOfTranscendental_X t htr).symm⟩

/-- Choose a rational parameter whose point at infinity is q. -/
def genusZeroEquiv (q : valuationSubringInProof k F) (hg : genusImpl k F = 0) :
    F ≃ₐ[k] RatFunc k :=
  (genusZeroParameter q hg).choose_spec.2.2.2.2.choose

theorem genusZeroEquiv_spec (q : valuationSubringInProof k F) (hg : genusImpl k F = 0) :
    let t := (genusZeroEquiv q hg).symm RatFunc.X
    q.valuationIdentity t = -1 ∧
      (∀ P : valuationSubringInProof k F, P ≠ q → 0 ≤ P.valuationIdentity t) ∧
      Transcendental k t ∧ k⟮t⟯ = ⊤ := by
  have hs := (genusZeroParameter q hg).choose_spec
  have he : genusZeroEquiv q hg (genusZeroParameter q hg).choose = RatFunc.X :=
    hs.2.2.2.2.choose_spec
  rw [← he, AlgEquiv.symm_apply_apply]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

#print axioms genusZeroParameter
#print axioms genusZeroEquiv_spec
end
end Buchi.S3
