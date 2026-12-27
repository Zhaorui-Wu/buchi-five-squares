import BranchTransfer

/-! A finite family of square roots already given in an ambient field
generates a function field in that same ambient field. -/
open IntermediateField AlgebraicFunctionFields.V
namespace Buchi.S4
noncomputable section

theorem adjoinSquareField {k D L J : Type} [Field k] [IsAlgClosed k] [Field D]
    [Algebra k D] [submoduleInProof_4 k D] [Field L] [Algebra k L] [Finite J]
    (e : D →ₐ[k] L) (t : J → L) (ht : ∀ j, ∃ a : D, t j ^ 2 = e a) :
    ∃ (Z : Type) (_ : Field Z) (_ : Algebra k Z) (_ : submoduleInProof_4 k Z)
      (_ : Algebra D Z) (_ : IsScalarTower k D Z) (ι : Z →ₐ[k] L) (r : J → Z),
      (∀ a, ι (algebraMap D Z a) = e a) ∧ (∀ j, ι (r j) = t j) ∧
      adjoin D (Set.range r) = ⊤ := by
  let : Algebra D L := e.toRingHom.toAlgebra
  let : IsScalarTower k D L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let Z := adjoin D (Set.range t)
  have hz : FiniteDimensional D Z := by
    apply finiteDimensional_adjoin
    rintro _ ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := ht j
    refine ⟨_,Polynomial.monic_X_pow_sub_C a (by decide : 2 ≠ 0),?_⟩
    rw [← Polynomial.aeval_def,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,ha]
    exact sub_self _
  have hf : submoduleInProof_4 k Z := by
    apply functionFieldOfRank (F := D)
    change 0 < Module.finrank (⊥ : IntermediateField D Z) Z
    rw [IntermediateField.finrank_bot']
    exact Module.finrank_pos
  let ι := Z.val.restrictScalars k
  let r : J → Z := fun j => ⟨t j, subset_adjoin D _ ⟨j,rfl⟩⟩
  refine ⟨Z,inferInstance,inferInstance,hf,inferInstance,inferInstance,ι,r,
    fun _ => rfl,fun _ => rfl,?_⟩
  apply lift_injective Z
  rw [lift_adjoin,lift_top,← Set.range_comp]
  rfl

#print axioms adjoinSquareField
end
end Buchi.S4
