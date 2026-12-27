import ParamChart
import PhysicalRestrict

open IntermediateField AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S3

namespace Buchi.S4.PhysicalChart
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] {x z : ℤ} {u v : D}
    {e : D →ₐ[AA] LaurentSeries AA} (he : PhysicalChart x z u v e)

include he in
theorem conjugate_u (σ : AA ≃ₐ[ℚ] AA) : conjugate σ (e u) = e u := by
  obtain ⟨s,hs,_⟩ := he.1
  rw [hs]
  exact conjugate_germ σ s

include he in
theorem conjugate_v (σ : AA ≃ₐ[ℚ] AA) : conjugate σ (e v) = e v := by
  rw [he.2]
  exact conjugate_germ σ (PowerSeries.C (z:ℚ) + PowerSeries.X)

variable [submoduleInProof_4 AA D] {P : MvPolynomial (Fin 2) ℤ}
    (h : PointedPlane P x z u v)

include he h in
theorem conjugate_mem_range (σ : AA ≃ₐ[ℚ] AA) (a : D) :
    conjugate σ (e a) ∈ e.toRingHom.range := by
  have hg : (⊤ : IntermediateField AA D).map e = AA⟮e u,e v⟯ := by
    rw [← h.gen, adjoin_map, Set.image_insert_eq, Set.image_singleton]
  have ha : e a ∈ AA⟮e u,e v⟯ := by
    rw [← hg]
    exact ⟨a, mem_top, rfl⟩
  have hm : conjugate σ (e a) ∈ AA⟮e u,e v⟯ := by
    apply conjugate_mem σ _ ha
    intro b hb
    rcases Set.mem_insert_iff.mp hb with hu | hv
    · rw [hu, he.conjugate_u σ]
      exact subset_adjoin AA _ (by simp)
    · rw [Set.mem_singleton_iff.mp hv, he.conjugate_v σ]
      exact subset_adjoin AA _ (by simp)
  rw [← hg] at hm
  obtain ⟨b,_,hb⟩ := hm
  exact ⟨b,hb⟩

/-- The action on the geometric function field obtained by restricting
coefficient conjugation at the given smooth rational branch. -/
def conjD (σ : AA ≃ₐ[ℚ] AA) : D ≃+* D :=
  restrictGerm e.toRingHom (he.conjugate_mem_range h) σ

theorem conjD_apply (σ : AA ≃ₐ[ℚ] AA) (a : D) :
    e (he.conjD h σ a) = conjugate σ (e a) :=
  restrictGerm_apply e.toRingHom (he.conjugate_mem_range h) σ a

theorem conjD_u (σ : AA ≃ₐ[ℚ] AA) : he.conjD h σ u = u :=
  e.injective ((he.conjD_apply h σ u).trans (he.conjugate_u σ))

theorem conjD_v (σ : AA ≃ₐ[ℚ] AA) : he.conjD h σ v = v :=
  e.injective ((he.conjD_apply h σ v).trans (he.conjugate_v σ))

theorem conjD_const (σ : AA ≃ₐ[ℚ] AA) (c : AA) :
    he.conjD h σ (algebraMap AA D c) = algebraMap AA D (σ c) := by
  apply (show Function.Injective e from e.injective)
  rw [he.conjD_apply, e.commutes, e.commutes, conjugate_const]

theorem conjD_one : he.conjD h 1 = 1 := by
  ext a
  apply (show Function.Injective e from e.injective)
  rw [he.conjD_apply]
  ext i
  rfl

theorem conjD_mul (σ τ : AA ≃ₐ[ℚ] AA) :
    he.conjD h (σ * τ) = he.conjD h σ * he.conjD h τ := by
  ext a
  apply (show Function.Injective e from e.injective)
  rw [RingAut.mul_apply, he.conjD_apply, he.conjD_apply, he.conjD_apply]
  ext i
  rfl

def conjDHom : (AA ≃ₐ[ℚ] AA) →* RingAut D where
  toFun := he.conjD h
  map_one' := he.conjD_one h
  map_mul' := he.conjD_mul h

#print axioms conjDHom
#print axioms conjD_const
end
end Buchi.S4.PhysicalChart
