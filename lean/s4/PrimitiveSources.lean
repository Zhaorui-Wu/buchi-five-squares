import PrimitiveTrace
open IntermediateField
namespace Buchi.S4

private theorem mapMemOfGen {K E L : Type} [Field K] [Field E] [Field L]
    [Algebra K E] {S : Set E} (hg : adjoin K S = ⊤) (T : Subfield L) (r : E →+* L)
    (hk : ∀ a : K, r (algebraMap K E a) ∈ T) (hs : ∀ a ∈ S, r a ∈ T) (x : E) :
    r x ∈ T := by
  have hle : (adjoin K S).toSubfield ≤ T.comap r := by
    rw [adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro a (⟨b,rfl⟩|ha)
    · exact hk b
    · exact hs a ha
  exact hle (show x ∈ (adjoin K S).toSubfield by rw [hg]; trivial)

variable {k R Z Ω J Γ : Type} [Field k] [Field R] [Field Z] [Field Ω]
  [Algebra k R] [Algebra k Z] [Algebra k Ω] [Algebra R Z] [Algebra Z Ω]
  [IsScalarTower k R Z] [IsScalarTower k Z Ω]

/-- The old ordinate, the first radicals and the conjugate products,
viewed in one geometric function field. -/
noncomputable def planeSources (y : R) (v : J → Z) (w : Γ → Ω) :
    Option (J ⊕ Γ) → Ω
  | none => algebraMap Z Ω (algebraMap R Z y)
  | some (.inl j) => algebraMap Z Ω (v j)
  | some (.inr g) => w g

theorem planeSourcesGenerate {a y : R} (hR : k⟮a,y⟯ = ⊤)
    {v : J → Z} (hZ : adjoin R (Set.range v) = ⊤)
    {w : Γ → Ω} (hΩ : adjoin Z (Set.range w) = ⊤)
    {x : Ω} (hx : x = algebraMap Z Ω (algebraMap R Z a)) :
    adjoin k⟮x⟯ (Set.range (planeSources y v w)) = ⊤ := by
  let S := adjoin k⟮x⟯ (Set.range (planeSources y v w))
  let T := S.toSubfield
  have hsrc (i : Option (J ⊕ Γ)) : planeSources y v w i ∈ T :=
    subset_adjoin _ _ ⟨i,rfl⟩
  have hR' (r : R) : algebraMap Z Ω (algebraMap R Z r) ∈ T := by
    apply mapMemOfGen hR T ((algebraMap Z Ω).comp (algebraMap R Z)) _ _ r
    · intro b
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R Z,
        ← IsScalarTower.algebraMap_apply k Z Ω]
      exact (S.restrictScalars k).algebraMap_mem b
    · intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | h
      · rw [RingHom.comp_apply, ← hx]
        exact S.algebraMap_mem (AdjoinSimple.gen k x)
      · rw [Set.mem_singleton_iff.mp h]
        exact hsrc none
  have hZ' (z : Z) : algebraMap Z Ω z ∈ T := by
    apply mapMemOfGen hZ T (algebraMap Z Ω) hR' _ z
    rintro _ ⟨j,rfl⟩
    exact hsrc (some (.inl j))
  apply top_unique
  intro z _
  apply mapMemOfGen hΩ T (RingHom.id _) hZ' _ z
  rintro _ ⟨g,rfl⟩
  exact hsrc (some (.inr g))

#print axioms planeSourcesGenerate
end Buchi.S4
