import PhysicalConjugate
import MarkTransport

/-! Transport an arbitrary expansion using the semilinear action from
the physical chart. An invariant expansion at the distinguished place
ensures that the transported place is distinguished iff the source is. -/
open IntermediateField AlgebraicFunctionFields.V Buchi.S3
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.PhysicalChart
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D}
  {e : D →ₐ[AA] LaurentSeries AA} (he : PhysicalChart x z u v e)
  (h : PointedPlane P x z u v) (σ : AA ≃ₐ[ℚ] AA)

def poleConj (ι : D →ₐ[AA] LaurentSeries AA) : D →ₐ[AA] LaurentSeries AA where
  toRingHom := (conjugate σ).toRingHom.comp (ι.toRingHom.comp (he.conjD h σ).symm.toRingHom)
  commutes' c := by
    change conjugate σ (ι ((he.conjD h σ).symm (algebraMap AA D c))) = _
    rw [transport_constants_symm σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ),
      ι.commutes,conjugate_const]
    exact congrArg (algebraMap AA (LaurentSeries AA)) (σ.apply_symm_apply c)

theorem poleConj_apply (ι : D →ₐ[AA] LaurentSeries AA) (a : D) :
    he.poleConj h σ ι (he.conjD h σ a) = conjugate σ (ι a) := by
  change conjugate σ (ι ((he.conjD h σ).symm (he.conjD h σ a))) = _
  rw [RingEquiv.symm_apply_apply]

theorem poleConj_order (p : valuationSubringInProof AA D) (ι : D →ₐ[AA] LaurentSeries AA)
    (hv : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a) :
    ∀ a ≠ 0, (he.poleConj h σ ι a).order =
      (transportPlace σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ) p).valuationIdentity a := by
  intro a ha
  obtain ⟨b,rfl⟩ := (he.conjD h σ).surjective a
  rw [he.poleConj_apply,conjugate_order,transportPlace_order]
  exact hv b ((map_ne_zero _).mp ha)

theorem poleConj_fixed (ι : D →ₐ[AA] LaurentSeries AA)
    (hu : conjugate σ (ι u) = ι u) (hv : conjugate σ (ι v) = ι v) :
    he.poleConj h σ ι = ι := by
  have eu := (he.poleConj_apply h σ ι u).trans hu
  have ev := (he.poleConj_apply h σ ι v).trans hv
  rw [he.conjD_u] at eu
  rw [he.conjD_v] at ev
  apply AlgHom.ext
  intro a
  have ha : a ∈ AA⟮u,v⟯ := by rw [h.gen]; trivial
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h₁|h₂
    · rw [h₁]; exact eu
    · rw [Set.mem_singleton_iff.mp h₂]; exact ev
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,map_inv₀,ha]

theorem polePlace_fixed (q : valuationSubringInProof AA D) (ιq : D →ₐ[AA] LaurentSeries AA)
    (hvq : ∀ a ≠ 0, (ιq a).order = q.valuationIdentity a)
    (hu : conjugate σ (ιq u) = ιq u) (hv : conjugate σ (ιq v) = ιq v) :
    transportPlace σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ) q = q := by
  have hq := he.poleConj_order h σ q ιq hvq
  rw [he.poleConj_fixed h σ ιq hu hv] at hq
  apply Subtype.ext
  ext a
  by_cases ha : a = 0
  · rw [ha,map_zero,map_zero]
  rw [valuationSubringInProof.subtypeIdentity _ ha,q.subtypeIdentity ha,← hq a ha,hvq a ha]

theorem exists_poleConj (p : valuationSubringInProof AA D) (ι : D →ₐ[AA] LaurentSeries AA)
    (hv : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a) :
    ∃ (p' : valuationSubringInProof AA D) (ι' : D →ₐ[AA] LaurentSeries AA),
      (∀ a ≠ 0, (ι' a).order = p'.valuationIdentity a) ∧
      ∀ a, ι' (he.conjD h σ a) = conjugate σ (ι a) :=
  ⟨_,_,he.poleConj_order h σ p ι hv,he.poleConj_apply h σ ι⟩

theorem exists_poleConj_fixed (p : valuationSubringInProof AA D) (ι : D →ₐ[AA] LaurentSeries AA)
    (hv : ∀ a ≠ 0, (ι a).order = p.valuationIdentity a)
    (q : valuationSubringInProof AA D) (ιq : D →ₐ[AA] LaurentSeries AA)
    (hvq : ∀ a ≠ 0, (ιq a).order = q.valuationIdentity a)
    (hu : conjugate σ (ιq u) = ιq u) (hw : conjugate σ (ιq v) = ιq v) :
    ∃ (p' : valuationSubringInProof AA D) (ι' : D →ₐ[AA] LaurentSeries AA),
      (∀ a ≠ 0, (ι' a).order = p'.valuationIdentity a) ∧
      (∀ a, ι' (he.conjD h σ a) = conjugate σ (ι a)) ∧ (p' = q ↔ p = q) := by
  refine ⟨_,_,he.poleConj_order h σ p ι hv,he.poleConj_apply h σ ι,?_⟩
  have hq := he.polePlace_fixed h σ q ιq hvq hu hw
  exact ⟨fun hp => (transportPlace σ.toRingEquiv (he.conjD h σ)
    (he.conjD_const h σ)).injective (hp.trans hq.symm),fun hp => hp.symm ▸ hq⟩

#print axioms exists_poleConj
#print axioms exists_poleConj_fixed
end
end Buchi.S4.PhysicalChart
