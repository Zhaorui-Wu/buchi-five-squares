import BranchCurve

/-! Realize the rational equations over the algebraic numbers, without
requiring a function-field structure on the original ambient field. -/
namespace Buchi.S2

open MvPolynomial IntermediateField Buchi.S5 MordellPlaneCurves.Arithmetic.PlaneModel

local notation "AA" => AlgebraicNumbers

theorem CurveRoom.branch_model {E : Type} [Field E] [CharZero E]
    {a : Fin 5 → E} {Y : Roots} {H : ℕ} (_c : CurveRoom a Y H) :
    ∃ (D : Type) (_ : Field D) (_ : CharZero D) (_ : Algebra AA D) (b : Fin 5 → D),
      (∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0) ∧
      adjoin AA (Set.range b) = ⊤ := by
  let φ : AA →ₐ[ℚ] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra AA (AlgebraicClosure E) := φ.toRingHom.toAlgebra
  let f := (algebraMap E (AlgebraicClosure E)).toRatAlgHom
  let w : Fin 5 → AlgebraicClosure E := fun i => f (a i)
  let D := adjoin AA (Set.range w)
  let b : Fin 5 → D := fun i => ⟨w i, subset_adjoin AA _ ⟨i, rfl⟩⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, b, ?_, ?_⟩
  · let g := D.val.toRingHom.toRatAlgHom
    intro F
    rw [← map_eq_zero_iff f f.injective, ← map_eq_zero_iff g g.injective,
      comp_aeval_apply, comp_aeval_apply]
    rfl
  · apply lift_injective D
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl

#print axioms CurveRoom.branch_model
end Buchi.S2
