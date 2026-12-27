import BranchToFrame
import FrameMain

open Module IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

def LocalGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l → LocalData P u v l

theorem LocalGeometry.frame (h : LocalGeometry) : FrameGeometry := by
  intro D _ _ _ P x z u v l f hg ht hd hl
  exact f.frameOfLocal ht hd hg hl (h D P x z u v l f hg ht hd hl)

/-- All three arithmetic inputs remain explicit, as do the geometric
inputs for infinity, genus zero and the local expansions in genus one. -/
theorem integer_height_of_branches (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (para : ParameterBound) (localData : LocalGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_frames hp abc mit boundary para localData.frame z hz hne

#print axioms LocalGeometry.frame
#print axioms integer_height_of_branches
end
end Buchi.S4
