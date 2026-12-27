import ParamConjugate
import MordellReturn

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {R : Type} [Field R] (e : R →+* LaurentSeries AA)
    (he : ∀ σ : AA ≃ₐ[ℚ] AA, ∀ a : R, conjugate σ (e a) ∈ e.range)

private def restrictFun (σ : AA ≃ₐ[ℚ] AA) (a : R) : R := (he σ a).choose

private theorem restrictFun_apply (σ : AA ≃ₐ[ℚ] AA) (a : R) :
    e (restrictFun e he σ a) = conjugate σ (e a) := (he σ a).choose_spec

/-- Restrict a Laurent coefficient automorphism to an invariant embedded field. -/
def restrictGerm (σ : AA ≃ₐ[ℚ] AA) : R ≃+* R where
  toFun := restrictFun e he σ
  invFun := restrictFun e he σ.symm
  left_inv a := e.injective (by
    rw [restrictFun_apply,restrictFun_apply,← conjugate_symm,RingEquiv.symm_apply_apply])
  right_inv a := e.injective (by
    rw [restrictFun_apply,restrictFun_apply,← conjugate_symm,RingEquiv.apply_symm_apply])
  map_add' a b := e.injective (by simp only [map_add,restrictFun_apply])
  map_mul' a b := e.injective (by simp only [map_mul,restrictFun_apply])

theorem restrictGerm_apply (σ : AA ≃ₐ[ℚ] AA) (a : R) :
    e (restrictGerm e he σ a) = conjugate σ (e a) := restrictFun_apply e he σ a

#print axioms restrictGerm_apply
end
end Buchi.S4
