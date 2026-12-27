import ParamTableAA
import ParamRelationMass

open Matrix MvPolynomial IntermediateField Module AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S4 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S2
namespace Buchi.S3.Param
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {d : ℕ} {l : ℝ}
  {I : Type} [Fintype I]

variable [Algebra ℚ D] [IsScalarTower ℚ AA D]

theorem relTable_iff (h : PointedPlane P x z u v) (ht : P.degreeOf 0 = P.totalDegree)
    (R : I → Plane) (hd : ∀ i, (R i).totalDegree ≤ d) (c : I → ℚ) :
    (relTable P d R).map (Int.castRingHom ℚ) *ᵥ c = 0 ↔
      ∑ i, c i • aeval ![u,v] (R i) = 0 := by
  have ht' := relTable_aa h ht R hd (fun i => algebraMap ℚ AA (c i))
  have hs (i) : (algebraMap ℚ AA (c i)) • aeval ![u,v] (R i) = c i • aeval ![u,v] (R i) := by
    rw [Algebra.smul_def,← IsScalarTower.algebraMap_apply,Algebra.smul_def]
  simp_rw [hs] at ht'
  rw [eq_comm (a := ∑ i, c i • aeval ![u,v] (R i)),ht',funext_iff]
  simp only [Prod.forall, Pi.zero_apply, Matrix.mulVec, dotProduct,Matrix.map_apply,
    Int.coe_castRingHom]
  refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun t => ?_
  rw [← (algebraMap ℚ AA).injective.eq_iff,map_zero,map_sum,eq_comm]
  simp [mul_comm]
#print axioms relTable_iff
end
end Buchi.S3.Param
