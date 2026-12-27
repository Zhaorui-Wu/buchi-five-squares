import GermOrbitField

/-! A finite Galois-stable collection of formal germs has a finite
coefficient field. We act on the distinct germs, not their labels. -/

open IntermediateField Module
namespace Buchi.S4
noncomputable section

variable {k ι J : Type*} [Field k] [CharZero k]

private def orbitMove (S : ι → J → k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) i, ∃ j, ∀ a, σ (S i a) = S j a)
    (σ : k ≃ₐ[ℚ] k) (s : Set.range S) : Set.range S :=
  ⟨fun a => σ (s.val a), by
    obtain ⟨i,hi⟩ := s.property
    obtain ⟨j,hj⟩ := h σ i
    exact ⟨j,funext fun a => by rw [← hi,hj]⟩⟩

private def orbitAction (S : ι → J → k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) i, ∃ j, ∀ a, σ (S i a) = S j a) :
    (k ≃ₐ[ℚ] k) →* Equiv.Perm (Set.range S) where
  toFun σ := {
    toFun := orbitMove S h σ
    invFun := orbitMove S h σ.symm
    left_inv := fun s => Subtype.ext (funext fun a => σ.symm_apply_apply (s.val a))
    right_inv := fun s => Subtype.ext (funext fun a => σ.apply_symm_apply (s.val a)) }
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private theorem orbitKernel (S : ι → J → k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) i, ∃ j, ∀ a, σ (S i a) = S j a) :
    (germOrbitField S).fixingSubgroup = (orbitAction S h).ker := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff,MonoidHom.mem_ker]
  constructor
  · intro hσ
    apply Equiv.ext
    rintro ⟨s,i,rfl⟩
    exact Subtype.ext (funext fun a => hσ _ (germOrbit_mem S i a))
  · intro he x hx
    refine IntermediateField.adjoin_induction ℚ (motive := fun y _ => σ y = y)
      ?_ (fun c => σ.commutes c) ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hy
      exact congrArg (fun p : Equiv.Perm (Set.range S) => (p ⟨S i,i,rfl⟩).val a) he
    · intro x y _ _ h₁ h₂
      rw [map_add,h₁,h₂]
    · intro x _ h₁
      rw [map_inv₀,h₁]
    · intro x y _ _ h₁ h₂
      rw [map_mul,h₁,h₂]

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Fintype ι]

/-- The degree is the order of the induced permutation group.
The coordinate type can be infinite and repetitions are allowed. -/
theorem germOrbit_degree (S : ι → J → k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) i, ∃ j, ∀ a, σ (S i a) = S j a) :
    FiniteDimensional ℚ (germOrbitField S) ∧
    finrank ℚ (germOrbitField S) ≤ Nat.factorial (Fintype.card ι) := by
  classical
  have : IsAlgClosure ℚ k := ⟨inferInstance,inferInstance⟩
  have : IsGalois ℚ k := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have he : finrank ℚ (germOrbitField S) = Nat.card (orbitAction S h).range := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,orbitKernel S h,Subgroup.index_ker]
  refine ⟨Module.finite_of_finrank_pos (he.symm ▸ Nat.card_pos),?_⟩
  rw [he]
  have hle : Nat.card (orbitAction S h).range ≤ Nat.card (Equiv.Perm (Set.range S)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_perm] at hle
  have hs : Nat.card (Set.range S) ≤ Nat.card ι :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization S) Set.rangeFactorization_surjective
  rw [Nat.card_eq_fintype_card (α := ι)] at hs
  exact hle.trans (Nat.factorial_le hs)

theorem germOrbitElement_degree (S : ι → k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) i, ∃ j, σ (S i) = S j) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range S)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (Set.range S)) ≤ Nat.factorial (Fintype.card ι) := by
  let s := fun i (_ : Unit) => S i
  have he : germOrbitField s = IntermediateField.adjoin ℚ (Set.range S) := by
    unfold germOrbitField
    congr 1
    ext x
    simp [s,Set.mem_range]
  rw [← he]
  apply germOrbit_degree
  intro σ i
  obtain ⟨j,hj⟩ := h σ i
  exact ⟨j,fun _ => hj⟩

theorem germOrbitSeries_degree (w : ι → PowerSeries k)
    (h : ∀ (σ : k ≃ₐ[ℚ] k) j, ∃ i, w i = PowerSeries.map σ.toRingEquiv.toRingHom (w j)) :
    FiniteDimensional ℚ (germOrbitField (fun j n => PowerSeries.coeff n (w j))) ∧
    finrank ℚ (germOrbitField (fun j n => PowerSeries.coeff n (w j))) ≤
      Nat.factorial (Fintype.card ι) := by
  refine germOrbit_degree _ ?_
  intro σ j
  obtain ⟨i,hi⟩ := h σ j
  refine ⟨i,fun n => ?_⟩
  rw [hi,PowerSeries.coeff_map]
  rfl

#print axioms germOrbit_degree
#print axioms germOrbitElement_degree
#print axioms germOrbitSeries_degree
end
end Buchi.S4
