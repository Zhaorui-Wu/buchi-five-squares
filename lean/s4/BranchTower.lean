import BranchTransfer
open AlgebraicFunctionFields.V Module IntermediateField
open scoped WithZero
noncomputable section
namespace Buchi.S4

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Field F] [Algebra k F] [submoduleInProof_4 k F]
  [Field E] [Algebra k E] [submoduleInProof_4 k E]
  [Algebra F E] [IsScalarTower k F E]

/-- Adjoin any family of radicals inside a geometric function field.
The induction is on actual field degree, not the number of labels:
dependent roots need no extra quadratic-layer assumption. The flag
allows both the everywhere-even and the unrestricted versions. -/
theorem radicalTower (S : Set E) (even : Prop)
    (hg : 1 ≤ genusImpl k F) (ht : adjoin F S = ⊤)
    (hs : ∀ t ∈ S, ∃ f : F, t ^ 2 = algebraMap F E f ∧
      (even → ∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0)) :
    genusImpl k F ≤ genusImpl k E ∧
      (even → genusImpl k F = 1 →
        genusImpl k E = 1 ∧ ∀ Q, (inclusion k F E).e Q = 1) := by
  suffices ∀ n : ℕ, (inclusion k F E).asIdealEqP ≤ n →
      genusImpl k F ≤ genusImpl k E ∧
      (even → genusImpl k F = 1 →
        genusImpl k E = 1 ∧ ∀ Q, (inclusion k F E).e Q = 1) from this _ le_rfl
  intro n
  induction n generalizing F with
  | zero =>
    intro hd
    exact False.elim ((inclusion k F E).finrankBound_5.not_ge hd)
  | succ n ih =>
    intro hd
    by_cases h : S ⊆ (⊥ : IntermediateField F E)
    · have hle := adjoin_le_iff.mpr h
      rw [ht] at hle
      have sur : Function.Surjective (algebraMap F E) := fun x =>
        mem_bot.mp (hle (show x ∈ (⊤ : IntermediateField F E) from trivial))
      obtain ⟨heq,hi⟩ := surjectiveGenus (k := k) sur
      exact ⟨heq.ge, fun _ h => ⟨heq.trans h,hi⟩⟩
    obtain ⟨t,htS,hn⟩ := Set.not_subset.mp h
    obtain ⟨f,hsq,he⟩ := hs t htS
    have hns (a : F) : a ^ 2 ≠ f := by
      intro ha
      have h' : t ^ 2 = algebraMap F E a ^ 2 := by rw [hsq, ← map_pow, ha]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with he | he
      · exact hn (mem_bot.mpr ⟨a,he.symm⟩)
      · exact hn (mem_bot.mpr ⟨-a,by rw [map_neg, ← he]⟩)
    let Z := F⟮t⟯
    let m := inclusion k F Z
    have : IsScalarTower k Z E := .of_algebraMap_eq
      (fun c => by
        rw [IsScalarTower.algebraMap_apply k F Z, IsScalarTower.algebraMap_apply k F E]
        rfl)
    let l := inclusion k Z E
    have hz : AdjoinSimple.gen F t ^ 2 = algebraMap F Z f :=
      Subtype.ext hsq
    obtain ⟨A⟩ := radicalLayer (k := k) hz hns (genTop t)
    have h2 : m.asIdealEqP = 2 := A.deg
    have : submoduleInProof_4 k Z := functionFieldOfRank (show 0 < m.asIdealEqP by omega)
    have hfg := genusMonotone A hg
    have hcomp : l.comp m = inclusion k F E := rfl
    have hsize := l.fieldRangeInProof m
    rw [hcomp, h2] at hsize
    have hn' : l.asIdealEqP ≤ n := by omega
    have hzgen : adjoin Z S = ⊤ := adjoin_eq_top_of_adjoin_eq_top F ht
    have hzs (x : E) (hx : x ∈ S) : ∃ g : Z, x ^ 2 = algebraMap Z E g ∧
        (even → ∀ P : valuationSubringInProof k Z, P.valuationIdentity g % 2 = 0) := by
      obtain ⟨g,hg₁,hg₂⟩ := hs x hx
      refine ⟨algebraMap F Z g, hg₁, fun e P => ?_⟩
      change P.valuationIdentity (m.φ g) % 2 = 0
      rw [m.valuationIdentityEqComapDistinct, Int.mul_emod, hg₂ e, mul_zero, Int.zero_emod]
    obtain ⟨hge,he'⟩ := ih (F := Z) (hg.trans hfg) hzgen hzs hn'
    refine ⟨hfg.trans hge, fun e hf => ?_⟩
    obtain ⟨hg',hu⟩ := he' e (evenGenus A (he e) hf)
    refine ⟨hg', fun Q => ?_⟩
    rw [← hcomp, (l.finrankBoundIdentity_7 m Q).2, show l.e Q = 1 from hu Q,
      show m.e (l.finrankBound Q) = 1 from evenIndex A _ (he e _), one_mul]

theorem evenTower (S : Set E) (hg : genusImpl k F = 1) (ht : adjoin F S = ⊤)
    (hs : ∀ t ∈ S, ∃ f : F, t ^ 2 = algebraMap F E f ∧
      ∀ P : valuationSubringInProof k F, P.valuationIdentity f % 2 = 0) :
    genusImpl k E = 1 ∧ ∀ Q, (inclusion k F E).e Q = 1 := by
  refine (radicalTower S True hg.ge ht ?_).2 trivial hg
  intro t h
  obtain ⟨f, hf, he⟩ := hs t h
  exact ⟨f,hf,fun _ => he⟩

theorem towerMonotone (S : Set E) (hg : 1 ≤ genusImpl k F) (ht : adjoin F S = ⊤)
    (hs : ∀ t ∈ S, ∃ f : F, t ^ 2 = algebraMap F E f) :
    genusImpl k F ≤ genusImpl k E := by
  refine (radicalTower S False hg ht ?_).1
  intro t h
  obtain ⟨f, hf⟩ := hs t h
  exact ⟨f,hf,fun e => e.elim⟩

#print axioms evenTower
#print axioms towerMonotone
end Buchi.S4
