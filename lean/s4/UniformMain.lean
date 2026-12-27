import ExpansionMain
import UniformLocal
import UniformFinite
import UniformPole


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

/-- Normalized charts are constructed, not assumed. -/
theorem PointedPlane.geometricCharts (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) : GeometricCharts P u v := by
  intro E _ _ p hp
  by_cases hx : p.valuationIdentity v < 0
  · exact h.uniformPole (uniformizable AA D) ht E p hx
  · exact h.uniform_finite ht E p (not_lt.mp hx) (hp.resolve_left hx) (uniformizable AA D)

/-- The remaining quantitative local coefficient estimate. -/
def JetGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B → JetEstimate P u v

theorem JetGeometry.expansions (h : JetGeometry) : ExpansionGeometry := by
  intro D _ _ _ P x z u v f hg ht hd
  exact ⟨f.geometricCharts ht,h D P x z u v f hg ht hd⟩

theorem integer_height_of_jets (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (sections : SectionGeometry) (jets : JetGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_expansions hp abc mit boundary sections jets.expansions z hz hne

#print axioms PointedPlane.geometricCharts
#print axioms JetGeometry.expansions
#print axioms integer_height_of_jets
end
end Buchi.S4
