import BranchContainer
import BranchFamily
open AlgebraicFunctionFields.V Module IntermediateField
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] in
theorem boundByContainer {L : Type} [Field L] [Algebra F L] (j : E →ₐ[F] L)
    (W : IntermediateField F L) [Module.Finite F W] (S : Set E)
    (ht : adjoin F S = ⊤) (hs : ∀ t ∈ S, j t ∈ W) :
    (inclusion k F E).asIdealEqP ≤ finrank F W := by
  have h : (⊤ : IntermediateField F E).map j ≤ W := by
    rw [← ht, adjoin_map, adjoin_le_iff]
    rintro _ ⟨t,ht,rfl⟩
    exact hs t ht
  have h' := finrank_le_of_le_right h
  rw [← ((⊤ : IntermediateField F E).equivMap j).toLinearEquiv.finrank_eq,
    IntermediateField.finrank_top'] at h'
  change finrank (⊥ : IntermediateField F E) E ≤ _
  rwa [IntermediateField.finrank_bot']

/-- The degree bound for the entire first family, including all labels
above a common pole. -/
theorem firstRank {κ : Type} (A : κ → Mark k F) (v : κ → E)
    (hg : genusImpl k F = 1) (hv : ∀ i, v i ^ 2 = algebraMap F E (A i).first)
    (ht : adjoin F (Set.range v) = ⊤) (i : κ) :
    (inclusion k F E).asIdealEqP ≤ 4 := by
  let L := AlgebraicClosure E
  let j := IsScalarTower.toAlgHom F E L
  obtain ⟨W,hfin,hd,hw⟩ := (A i).rootContainer hg L
  refine (boundByContainer (k := k) j W _ ht ?_).trans hd
  rintro _ ⟨a,rfl⟩
  apply hw _ (A a).first
  · rw [← map_pow, hv, j.commutes]
  · intro P
    rw [(A a).valFirst]
    exact (A a).evenX P

/-- A family with the same parity divisor lies in the composite of one
distinguished quadratic field and the degree-four even class extension.
Multiplying rather than dividing the roots gives even orders. -/
theorem secondRank (M : Mark k F) (hg : genusImpl k F = 1)
    {η : E} {f : F} (hη : η ^ 2 = algebraMap F E f) (hf : f ≠ 0)
    (S : Set E) (ht : adjoin F S = ⊤)
    (hs : ∀ t ∈ S, ∃ g : F, t ^ 2 = algebraMap F E g ∧
      ∀ P : valuationSubringInProof k F, P.valuationIdentity g % 2 = P.valuationIdentity f % 2) :
    (inclusion k F E).asIdealEqP ≤ 8 := by
  let L := AlgebraicClosure E
  let j := IsScalarTower.toAlgHom F E L
  obtain ⟨W,hfin,hd,hw⟩ := M.rootContainer hg L
  have hη' : j η ^ 2 = algebraMap F L f := by rw [← map_pow, hη, j.commutes]
  obtain ⟨hηfin,hηdeg⟩ := rootDegree hη'
  let T := W ⊔ F⟮j η⟯
  have hd' : finrank F T ≤ 8 := (finrank_sup_le _ _).trans (Nat.mul_le_mul hd hηdeg)
  refine (boundByContainer (k := k) j T _ ht ?_).trans hd'
  intro t h
  obtain ⟨g,hg',hp⟩ := hs t h
  by_cases h0 : g = 0
  · simp [h0] at hg'
    rw [hg',map_zero]
    exact zero_mem _
  have htη : j t * j η ∈ W := by
    apply hw _ (g*f)
    · rw [mul_pow, hη', ← map_pow, hg', j.commutes, map_mul]
    · intro P
      rw [P.orderIdentity_2 h0 hf]
      have := hp P
      omega
  have hne : j η ≠ 0 := by
    intro he
    exact ((map_ne_zero _).mpr hf : algebraMap F L f ≠ 0) (by rw [← hη', he]; simp)
  have hm : j η ∈ T := (show F⟮j η⟯ ≤ T from le_sup_right) (mem_adjoin_simple_self F (j η))
  have hz := T.div_mem ((show W ≤ T from le_sup_left) htη) hm
  rwa [mul_div_cancel_right₀ _ hne] at hz

#print axioms firstRank
#print axioms secondRank
end Buchi.S4
