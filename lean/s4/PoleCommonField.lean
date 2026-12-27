import PoleOrbitDegree

open IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

/-- All coefficients of finitely many algebraic branches and all their
finite origins fit into a single finite Galois extension of E. -/
theorem pole_common_field (E : IntermediateField ℚ AA) [NumberField E]
    {I : Type} [Fintype I] (f : I → PowerSeries AA) (α : I → Option AA)
    (hf : ∀ i, FiniteDimensional ℚ (poleOrbitField (f i))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K)
      (_ : IsGalois E K) (φ : K →ₐ[E] AA),
      (∀ i n, ∃ c, φ c = coeff n (f i)) ∧ (∀ i z, α i = some z → ∃ c, φ c = z) := by
  let M (i : I) := poleOrbitField (f i) ⊔ ℚ⟮(α i).getD 0⟯
  have hm (i : I) : FiniteDimensional ℚ (M i) := by
    have : FiniteDimensional ℚ ℚ⟮(α i).getD 0⟯ :=
      adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    exact IntermediateField.finiteDimensional_sup _ _
  let L := E ⊔ ⨆ i, M i
  have hL : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  let F := IntermediateField.extendScalars (show E ≤ L from le_sup_left)
  have : FiniteDimensional ℚ F := hL
  have : FiniteDimensional E F := FiniteDimensional.right ℚ E F
  let K := normalClosure E F AA
  have : FiniteDimensional ℚ K := FiniteDimensional.trans ℚ E K
  have : NumberField K := {}
  have : IsGalois E K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hK (i : I) {x : AA} (hx : x ∈ M i) : x ∈ K := by
    apply F.le_normalClosure
    change x ∈ L
    exact (le_sup_of_le_right (le_iSup M i) : M i ≤ L) hx
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,K.val,?_,?_⟩
  · intro i n
    exact ⟨⟨_,hK i ((show poleOrbitField (f i) ≤ M i from le_sup_left)
      (poleOrbit_mem (f i) n))⟩,rfl⟩
  · intro i z hz
    refine ⟨⟨z,hK i ((show ℚ⟮(α i).getD 0⟯ ≤ M i from le_sup_right) ?_)⟩,rfl⟩
    rw [hz]
    exact mem_adjoin_simple_self ℚ z

#print axioms pole_common_field
end
end Buchi.S4
