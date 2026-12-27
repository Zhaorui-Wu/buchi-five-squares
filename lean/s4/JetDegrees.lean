import UniformMain

open IntermediateField AlgebraicFunctionFields.V Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window.NF Buchi.S4.Window.NF.RR

namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D}

/-- The power basis over the projection field witnesses nonvanishing of
the trace determinant over any coefficient field of the plane equation. -/
theorem PointedPlane.jetDegrees (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (E : IntermediateField ℚ AA) :
    polarDet P E ≠ 0 ∧
      (∀ i, (scaledOver E (planeA P) (planeQ P) i).natDegree ≤ P.degreeOf 0 - i.val) ∧
      0 < P.degreeOf 0 := by
  obtain ⟨_,hn,_,w,hw⟩ := h.power ht
  refine ⟨?_,?_,hn⟩
  · have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
    obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
    intro hz
    apply gramEvalNe (E := E) (planeQ P) hn w hw hev (planeEquation P u v ht h.generic)
    unfold polarDet at hz
    rw [hz,Polynomial.map_zero,map_zero]
  · intro i
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,scaledOver_map]
    exact scaledDegrees _ (planeQ_degree P ht) i

#print axioms PointedPlane.jetDegrees
end
end Buchi.S4
