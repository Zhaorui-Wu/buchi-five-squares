import PrimitivePoles
open AlgebraicFunctionFields.V Module IntermediateField
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

/-- Distinct marked places ensure at most one factor can contribute a
pole. In particular the bound does not grow with the number of factors. -/
theorem productPoles {I J : Type} [Fintype I]
    (D : J → Mark k F) (v : J → E)
    (hv : ∀ j, v j ^ 2 = algebraMap F E (D j).first)
    {a : F} (hq : ∀ j, (D j).q.valuationIdentity a < 0)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q)) :
    (∏ i, (v (d i) - algebraMap k E (D (d i)).a)) ∈
      pImpl (natDegreeBound k (algebraMap F E a))⁻ := by
  classical
  apply poleOrderIff.mpr
  intro Q
  rw [valProd _ _ (fun i => ((D (d i)).factors_ne (hv (d i))).1)]
  let P := (inclusion k F E).finrankBound Q
  have reg (i : I) (h : P ≠ (D (d i)).q) :
      0 ≤ Q.valuationIdentity (v (d i) - algebraMap k E (D (d i)).a) :=
    regularShift Q ((firstPoleOrder _ (hv _) (hq _) Q).2 h) _
  by_cases h : ∃ i, P = (D (d i)).q
  · obtain ⟨i,hi⟩ := h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun j hj => reg j (fun h =>
      (Finset.mem_erase.mp hj).1 (hd (h.symm.trans hi))))
    by_cases ht : Q.valuationIdentity (v (d i)) < 0
    · rw [shiftPole Q ht]
      exact (firstPoleOrder _ (hv _) (hq _) Q).1
    · exact (min_le_right _ _).trans (regularShift Q (not_lt.mp ht) _)
  · exact (min_le_right _ _).trans (Finset.sum_nonneg (fun i _ => reg i (fun h' => h ⟨i,h'⟩)))

variable {X : Type} [Field X] [Algebra k X] [submoduleInProof_4 k X]
  [Algebra E X] [IsScalarTower k E X]

theorem planeSourcesPoles {I J Γ : Type} [Fintype I]
    (D : J → Mark k F) (v : J → E)
    (hv : ∀ j, v j ^ 2 = algebraMap F E (D j).first)
    (d : I → J) (hd : Function.Injective (fun i => (D (d i)).q))
    {η : X} (hη : η ^ 2 = algebraMap E X (∏ j, (v (d j) - algebraMap k E (D (d j)).a)))
    (σ : Γ → X ≃+* X)
    (hσ : ∀ g, ∃ τ : J → J,
      (∀ j j', (D (τ j)).q = (D (τ j')).q → (D j).q = (D j').q) ∧
      ∀ j, σ g (algebraMap E X (v j - algebraMap k E (D j).a)) =
        algebraMap E X (v (τ j) - algebraMap k E (D (τ j)).a))
    {a r : F} (hq : ∀ j, (D j).q.valuationIdentity a < 0)
    (hr : r ∈ pImpl (natDegreeBound k a)⁻)
    (j : Option (J ⊕ Γ)) :
    planeSources r v (fun g => σ g η) j ∈
      pImpl (natDegreeBound k (algebraMap E X (algebraMap F E a)))⁻ := by
  rcases j with _ | (j | g)
  · exact polePull (polePull hr)
  · exact polePull (poleOrderIff.mpr (fun Q => (firstPoleOrder _ (hv j) (hq j) Q).1))
  · obtain ⟨τ, hτ, hm⟩ := hσ g
    apply rootPole
    change (σ g η) ^ 2 ∈ _
    rw [← map_pow, hη, map_prod, map_prod]
    simp_rw [hm]
    rw [← map_prod]
    exact polePull (productPoles D v hv hq (τ ∘ d) (fun i i' h => hd (hτ _ _ h)))

#print axioms planeSourcesPoles
end Buchi.S4
