import GeometricFinite

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- Extend constants only after choosing the actual primitive projection. -/
theorem planeExtend {E : Type} [Field E] [CharZero E]
    (u v : E) (P : Plane) (ht : Transcendental ℤ u)
    (hz : aeval ![u,v] P = 0) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra AA D) (x z : D),
      Transcendental ℤ x ∧ AA⟮x,z⟯ = ⊤ ∧ aeval ![x,z] P = 0 := by
  let T := AlgebraicClosure E
  let φ : AA →ₐ[ℚ] T := IsAlgClosed.lift
  let : Algebra AA T := φ.toRingHom.toAlgebra
  let ι := algebraMap E T
  let D := AA⟮ι u,ι v⟯
  let x : D := ⟨ι u,mem_adjoin_pair_left _ _ _⟩
  let z : D := ⟨ι v,mem_adjoin_pair_right _ _ _⟩
  refine ⟨D,inferInstance,inferInstance,x,z,?_,?_,?_⟩
  · exact (transcendental_algebraMap_iff (algebraMap D T).injective).mp
      (S2.trans_emb ι ι.injective ht)
  · apply lift_injective D
    rw [lift_adjoin,lift_top,Set.image_insert_eq,Set.image_singleton]
  · apply (algebraMap D T).injective
    have h₁ := comp_aeval_apply ![u,v] ι.toIntAlgHom P
    have h₂ := comp_aeval_apply ![x,z] (algebraMap D T).toIntAlgHom P
    rw [hz,map_zero] at h₁
    rw [map_zero]
    have he : (fun j => (algebraMap D T).toIntAlgHom (![x,z] j)) =
        (fun j => ι.toIntAlgHom (![u,v] j)) := by
      funext j; fin_cases j <;> rfl
    rw [he] at h₂
    exact h₂.trans h₁.symm

#print axioms planeExtend
end
end Buchi.S4
