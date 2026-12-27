import OrdersMain
import PoleSupply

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

/-- One chart per exceptional place over the algebraic numbers, plus
the quantitative estimate on the resulting normalized power series.
No descent field, branch list, preferred pole, rank, height of a
generator, or marked Weierstrass equation is part of this input. -/
def ExpansionGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B → GeometricCharts P u v ∧ JetEstimate P u v

theorem ExpansionGeometry.poles (h : ExpansionGeometry) : PoleGeometry := by
  intro D _ _ _ P x z u v f hg ht hd
  obtain ⟨hs,hj⟩ := h D P x z u v f hg ht hd
  exact poleBranches_iff_two.mp (f.poleBranches ht hd hs hj)

theorem integer_height_of_expansions (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (sections : SectionGeometry) (jets : ExpansionGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_sections hp abc mit boundary sections jets.poles z hz hne

#print axioms ExpansionGeometry.poles
#print axioms integer_height_of_expansions
end
end Buchi.S4
