import Mathlib

open Module IntermediateField
namespace Buchi.S4

/-- Simultaneous avoidance over an arbitrary characteristic-zero field.
Each nonzero linear functional costs only one forbidden scalar, even
when coefficients are chosen successively. -/
theorem smallWeights {P I L : Type} [Fintype P] [Fintype I] [Field L] [CharZero L]
    (a : P → I → L) (h : ∀ p, ∃ i, a p i ≠ 0) :
    ∃ c : I → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ Fintype.card P + 1) ∧
      ∀ p, ∑ i, (c i : L) * a p i ≠ 0 := by
  classical
  suffices ∀ S : Finset I, ∃ c : I → ℕ,
      (∀ i, 1 ≤ c i ∧ c i ≤ Fintype.card P + 1) ∧
      ∀ p, (∃ i ∈ S, a p i ≠ 0) → ∑ i ∈ S, (c i : L) * a p i ≠ 0 by
    obtain ⟨c, hc, hv⟩ := this Finset.univ
    exact ⟨c, hc, fun p => hv p (by simpa using h p)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨c, hc, hv⟩ := ih
    let old := fun p => ∑ j ∈ S, (c j : L) * a p j
    let bad := Finset.univ.image fun p => -old p / a p i
    let pool := Finset.Icc 1 (Fintype.card P + 1)
    have hcard : bad.card < (pool.image ((↑) : ℕ → L)).card := by
      rw [Finset.card_image_of_injective pool Nat.cast_injective]
      have hs : bad.card ≤ Fintype.card P := Finset.card_image_le.trans_eq Finset.card_univ
      simpa [pool, Nat.card_Icc] using Nat.lt_succ_of_le hs
    obtain ⟨_, hx, hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨Function.update c i t, fun j => ?_, fun p hp => ?_⟩
    · by_cases he : j = i
      · subst j; simpa using Finset.mem_Icc.mp ht
      · simpa [he] using hc j
    · have hold : ∑ j ∈ S, ((Function.update c i t) j : L) * a p j = old p := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      rw [Finset.sum_insert hi, hold, Function.update_self]
      by_cases hz : a p i = 0
      · rw [hz, mul_zero, zero_add]
        apply hv p
        obtain ⟨j,hj,hpj⟩ := hp
        exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),hpj⟩
      · intro he
        apply hbad
        exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _, ((eq_div_iff hz).mpr
          (eq_neg_of_add_eq_zero_left he)).symm⟩

/-- Compare with one fixed embedding. The other n−1 embeddings each
supply at most one witness. No enumeration or finite bound on the
original generating family is needed. -/
theorem smallPrimitive {F E I : Type} [Field F] [CharZero F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (u : I → E)
    (hgen : adjoin F (Set.range u) = ⊤) :
    ∃ (P : Type) (_ : Fintype P) (g : P → I) (c : P → ℕ),
      Fintype.card P < finrank F E ∧ (∀ i, 1 ≤ c i ∧ c i ≤ finrank F E) ∧
      F⟮∑ i, (c i : E) * u (g i)⟯ = ⊤ := by
  classical
  let L := AlgebraicClosure E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let φ : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
  let P := {ψ : E →ₐ[F] L // ψ ≠ φ}
  have hcard : Fintype.card P < finrank F E := by
    rw [← AlgHom.card F E L]
    apply Fintype.card_lt_of_injective_not_surjective (fun p : P => p.val) Subtype.val_injective
    intro hs
    obtain ⟨p,hp⟩ := hs φ
    exact p.property hp
  have sep (p : P) : ∃ i, φ (u i) ≠ p.val (u i) := by
    by_contra! h
    apply p.property
    symm
    apply AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top_iff.mp hgen)
    rintro _ ⟨i,rfl⟩
    exact h i
  choose g hg using sep
  let a : P → P → L := fun p q => φ (u (g q)) - p.val (u (g q))
  obtain ⟨c,hc,hsep⟩ := smallWeights a (fun p => ⟨p,sub_ne_zero.mpr (hg p)⟩)
  refine ⟨P,inferInstance,g,c,hcard,fun i => ⟨(hc i).1,(hc i).2.trans hcard⟩,?_⟩
  apply (Field.primitive_element_iff_algHom_eq_of_eval F L
    (fun _ => IsAlgClosed.splits _) _ φ).mpr
  intro ψ he
  by_contra hne
  apply hsep ⟨ψ,Ne.symm hne⟩
  simp only [map_sum,map_mul,map_natCast] at he
  simp only [a,mul_sub,Finset.sum_sub_distrib,he,sub_self]

#print axioms smallPrimitive
end Buchi.S4
