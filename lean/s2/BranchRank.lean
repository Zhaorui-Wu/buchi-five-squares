import BranchRankBase

/-! Transport the rational coordinate field and its distinguished
one-variable subfield at the same time. -/
open IntermediateField MvPolynomial Buchi.S5
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S2
open ProjectChoice Buchi.S4.Window
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Poly" => MvPolynomial (Fin 5) ℚ
variable {E D : Type} [Field E] [CharZero E] [Field D] [CharZero D]
  {a : Fin 5 → E} {b : Fin 5 → D} {Y : Roots} {H : ℕ}

private theorem branch_fraction (ha : adjoin ℚ (Set.range a) = ⊤) :
    IsFractionRing (aeval a : Poly →ₐ[ℚ] E).range E := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ adjoin ℚ (Set.range a) := by rw [ha]; trivial
  obtain ⟨p,q,hx⟩ := (mem_adjoin_range_iff ℚ a _).mp hx
  exact ⟨⟨_,p,rfl⟩,⟨_,q,rfl⟩,hx⟩

/-- Equality of rational relation ideals induces an isomorphism on
the fields of fractions of the two coordinate rings. -/
theorem branch_equiv (ha : adjoin ℚ (Set.range a) = ⊤)
    (hb : adjoin ℚ (Set.range b) = ⊤)
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0) :
    ∃ e : E ≃+* D, ∀ j, e (a j) = b j := by
  let f : Poly →ₐ[ℚ] E := aeval a
  let g : Poly →ₐ[ℚ] D := aeval b
  have hk : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom := by
    ext p
    exact he p
  let e : f.range ≃+* g.range :=
    ((Ideal.quotientKerEquivRange f).toRingEquiv.symm.trans (Ideal.quotEquivOfEq hk)).trans
      (Ideal.quotientKerEquivRange g).toRingEquiv
  have h (p : Poly) : e (f.rangeRestrict p) = g.rangeRestrict p := by
    have hp : (Ideal.quotientKerEquivRange f).toRingEquiv.symm (f.rangeRestrict p) =
        Ideal.Quotient.mk _ p := by
      exact (Ideal.quotientKerEquivRange f).toRingEquiv.symm_apply_apply (Ideal.Quotient.mk _ p)
    change (Ideal.quotientKerEquivRange g).toRingEquiv (Ideal.quotEquivOfEq hk
      ((Ideal.quotientKerEquivRange f).toRingEquiv.symm (f.rangeRestrict p))) = _
    rw [hp]
    rfl
  let : IsFractionRing f.range E := branch_fraction ha
  let : IsFractionRing g.range D := branch_fraction hb
  refine ⟨IsFractionRing.ringEquivOfRingEquiv e, fun j => ?_⟩
  have hj := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := E) (L := D)
    e (f.rangeRestrict (X j))
  rw [h] at hj
  change IsFractionRing.ringEquivOfRingEquiv e (f (X j)) = g (X j) at hj
  simpa only [f,g,aeval_X] using hj

private theorem branch_restrict_eval (i : Fin 5) (p : Poly) :
    (aeval (restrictCoords ℚ⟮a i⟯ a) p : E) = aeval a p :=
  comp_aeval_apply _ (adjoin ℚ⟮a i⟯ (Set.range a)).val.toRingHom.toRatAlgHom p

private theorem branch_restrict_gen (i : Fin 5) :
    adjoin ℚ (Set.range (restrictCoords ℚ⟮a i⟯ a)) = ⊤ := by
  refine eq_top_iff.mpr (fun x _ => ?_)
  have hsub : ({a i} : Set E) ⊆ Set.range a := Set.singleton_subset_iff.mpr (Set.mem_range_self i)
  have h : (adjoin ℚ⟮a i⟯ (Set.range a)).restrictScalars ℚ = adjoin ℚ (Set.range a) := by
    rw [adjoin_adjoin_left,Set.union_eq_self_of_subset_left hsub]
  have hx : (x : E) ∈ adjoin ℚ (Set.range a) := by rw [← h]; exact x.2
  obtain ⟨p,q,hpq⟩ := (mem_adjoin_range_iff ℚ a _).mp hx
  refine (mem_adjoin_range_iff ℚ _ _).mpr ⟨p,q,Subtype.ext ?_⟩
  rw [← branch_restrict_eval i p,← branch_restrict_eval i q] at hpq
  exact hpq

private theorem branch_base_equiv {k L R : Type} [Field k] [Field L] [Field R]
    [Algebra k L] [Algebra k R] {x : L} {y : R} (hx : Transcendental k x)
    (hy : Transcendental k y) :
    ∃ u : k⟮x⟯ ≃+* k⟮y⟯, u (AdjoinSimple.gen k x) = AdjoinSimple.gen k y := by
  let u := (RatFunc.algEquivOfTranscendental x hx).symm.trans
    (RatFunc.algEquivOfTranscendental y hy)
  refine ⟨u.toRingEquiv, ?_⟩
  change u (AdjoinSimple.gen k x) = _
  rw [AlgEquiv.trans_apply,RatFunc.algEquivOfTranscendental_symm_gen]
  exact Subtype.ext (RatFunc.algEquivOfTranscendental_X y hy)

theorem branch_rank_eq (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0)
    (i : Fin 5) (ha : Transcendental ℚ (a i)) (hb : Transcendental ℚ (b i)) :
    Module.finrank ℚ⟮a i⟯ (adjoin ℚ⟮a i⟯ (Set.range a)) =
    Module.finrank ℚ⟮b i⟯ (adjoin ℚ⟮b i⟯ (Set.range b)) := by
  have hres (p : Poly) : aeval (restrictCoords ℚ⟮a i⟯ a) p = 0 ↔
      aeval (restrictCoords ℚ⟮b i⟯ b) p = 0 := by
    have h := he p
    rw [← branch_restrict_eval (a := a) i p, ← branch_restrict_eval (a := b) i p] at h
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact h
  obtain ⟨e,he'⟩ := branch_equiv (branch_restrict_gen i) (branch_restrict_gen i) hres
  obtain ⟨u,hu⟩ := branch_base_equiv ha hb
  apply Algebra.finrank_eq_of_equiv_equiv u e
  let A := adjoin ℚ⟮a i⟯ (Set.range a)
  let B' := adjoin ℚ⟮b i⟯ (Set.range b)
  let f := (algebraMap ℚ⟮b i⟯ B').comp u.toRingHom
  let g := e.toRingHom.comp (algebraMap ℚ⟮a i⟯ A)
  have hfg : f.toRatAlgHom = g.toRatAlgHom := by
    apply adjoin_algHom_ext ℚ
    rintro _ rfl
    change algebraMap ℚ⟮b i⟯ B' (u (AdjoinSimple.gen ℚ (a i))) = _
    rw [hu]
    exact (he' i).symm
  exact congrArg AlgHom.toRingHom hfg

private theorem branch_finite_of_eq {k L K R : Type} [Field k] [Field L] [Field K]
    [Field R] [Algebra k L] [Algebra K R] [FiniteDimensional k L]
    (h : Module.finrank k L = Module.finrank K R) : FiniteDimensional K R :=
  Module.finite_of_finrank_pos (Module.finrank_pos.trans_eq h)

theorem CurveRoom.branch_rank [Algebra AA D] (c : CurveRoom a Y H)
    (he : ∀ F : Poly, aeval a F = 0 ↔ aeval b F = 0) (hg : adjoin AA (Set.range b) = ⊤)
    (i : Fin 5) (hi : i = 0 ∨ i = 1) (ht : Transcendental AA (b i)) :
    FiniteDimensional AA⟮b i⟯ D ∧ Module.finrank AA⟮b i⟯ D ≤ 8*(16*M) := by
  have hb : Transcendental ℚ (b i) := ht.of_tower_top (K := ℚ)
  have ha : Transcendental ℚ (a i) := by
    rintro ⟨p,hp,h⟩
    have h' := he (Polynomial.aeval (X i : Poly) p)
    rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,aeval_X,aeval_X] at h'
    exact hb ⟨p,hp,h'.mp h⟩
  obtain ⟨hf,hd⟩ := c.degree i hi (fun h => ha ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mp h))
  have h := branch_rank_eq he i ha hb
  exact branch_rank_base hg i (branch_finite_of_eq h) (h.symm.trans_le hd)

#print axioms branch_equiv
#print axioms branch_rank_eq
#print axioms CurveRoom.branch_rank

end
end Buchi.S2
