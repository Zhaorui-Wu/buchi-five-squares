import BranchIndex
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

omit [CharZero k] [submoduleInProof_4 k E] in
/-- A positive relative finrank transfers the function-field instance.
The chosen transcendental parameter is the image of one downstairs. -/
theorem functionFieldOfRank (hd : 0 < (inclusion k F E).asIdealEqP) :
    submoduleInProof_4 k E := by
  obtain ⟨t, ht, hf⟩ := submoduleInProof_4.ex (k := k) (F := F)
  let m := inclusion k F E
  refine ⟨m.φ t, transcendentalInProof_54 m ht, Module.finite_of_finrank_pos ?_⟩
  change 0 < finrank k⟮m.φ t⟯.toSubfield E
  rw [toSubfieldIdentity, finrankIdentity_56]
  exact Nat.mul_pos (show 0 < finrank k⟮t⟯ F from finrank_pos) hd

omit [CharZero k] in
/-- A generating family already in the base gives the identity case,
even when the two Lean field types differ. -/
theorem surjectiveGenus (hs : Function.Surjective (algebraMap F E)) :
    genusImpl k E = genusImpl k F ∧ ∀ Q, (inclusion k F E).e Q = 1 := by
  let m := inclusion k F E
  constructor
  · obtain ⟨N,h⟩ := genusGenus (k := k) (F := F)
    obtain ⟨M,g⟩ := genusGenus (k := k) (F := E)
    obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
    let D := Finsupp.single P (max M N)
    have hd : D.degree = max M N := Finsupp.degree_single P _
    have hm : (m.pull D).degree = D.degree := by
      rw [m.pullEqDegree, m.surjectiveIff_3.mpr hs]; simp
    let L : pImpl D →ₗ[k] pImpl (m.pull D) :=
      { toFun := fun a => ⟨m.φ a, (m.pullIff_4 D a).mpr a.2⟩
        map_add' := fun a b => Subtype.ext (m.φ.map_add a b)
        map_smul' := fun c a => Subtype.ext ((IsScalarTower.toAlgHom k F E).toLinearMap.map_smul c a) }
    have hb : Function.Bijective L := by
      constructor
      · exact fun a b h => Subtype.ext (m.φ.injective (congrArg Subtype.val h))
      · rintro ⟨z,hz⟩
        obtain ⟨a,rfl⟩ := hs z
        exact ⟨⟨a,(m.pullIff_4 D a).mp hz⟩,rfl⟩
    have hr : canonicalHeights_2 D = canonicalHeights_2 (m.pull D) :=
      (LinearEquiv.ofBijective L hb).finrank_eq
    have hF := h D (by omega)
    have hE := g (m.pull D) (by omega)
    omega
  · intro Q
    obtain ⟨a, ha⟩ := hs Q.u
    have h := Q.withZeroIdentity.2.1
    rw [← show m.φ a = Q.u from ha, m.valuationIdentityEqComapDistinct] at h
    have hp := m.valuePos Q
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) (show m.e Q ∣ 1 from ⟨_, h.symm⟩)
    change m.e Q = 1
    omega

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F] [submoduleInProof_4 k E] in
theorem genTop (t : E) : F⟮AdjoinSimple.gen F t⟯ = ⊤ := by
  apply IntermediateField.lift_injective F⟮t⟯
  rw [lift_top, lift_adjoin_simple]
  rfl

#print axioms functionFieldOfRank
#print axioms surjectiveGenus
end Buchi.S4
