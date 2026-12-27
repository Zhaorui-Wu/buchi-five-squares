import TransportPlaneHeight
import TransportPlaneSection
import PhysicalConjugate
import MarkTransport

open AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S3 Buchi.S4.Window.NF

namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D} {l : ℝ}
  {e : D →ₐ[AA] LaurentSeries AA}

/-- Transport the defining numerator and its number field, preserving both
    the normalized heights and the section identity at the generic point. -/
theorem PlaneMark.transport (h : PointedPlane P x z u v)
    (he : PhysicalChart x z u v e) (σ : AA ≃ₐ[ℚ] AA)
    {m : Mark AA D} (hm : PlaneMark P u v l m) :
    PlaneMark P u v l (m.transport σ.toRingEquiv (he.conjD h σ) (he.conjD_const h σ)) := by
  obtain ⟨E,_,N,α,β,hE,hN,ha,hα,hβ,hx⟩ := hm
  let φ := E.equivMap σ.toAlgHom
  let _ : NumberField (E.map σ.toAlgHom) := {}
  refine ⟨E.map σ.toAlgHom,inferInstance,fun i => (N i).map φ.toRingEquiv.toRingHom,σ α,σ β,
    φ.toLinearEquiv.finrank_eq.symm.trans_le hE,hN.transport φ,ha.transport σ,
    hα.transport σ,hβ.transport σ,?_⟩
  change he.conjD h σ m.x = _
  rw [hx, map_add, map_mul, he.conjD_const h σ, he.conjD_const h σ,
    RR.transport_section σ (he.conjD h σ) (he.conjD_const h σ) (he.conjD_v h σ)
      φ (fun _ => rfl) (he.conjD_u h σ)]

#print axioms PlaneMark.transport
end
end Buchi.S4
