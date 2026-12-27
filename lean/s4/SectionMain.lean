import PoleShift
import ParamCoordinates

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

/-- Only order two is needed, and only the degree of the field of the pole. -/
def PoleGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B →
      ∃ (q : valuationSubringInProof AA D) (L : IntermediateField ℚ AA) (_ : NumberField L),
        q.valuationIdentity v < 0 ∧ finrank ℚ L ≤ B ∧ Resolved P u v q L 2

theorem PoleGeometry.frame (h : PoleGeometry) : FrameGeometry := by
  intro D _ _ _ P x z u v l f hg ht hd hl
  exact f.frameOfBranches ht hd hg hl (poleBranches_iff_two.mpr (h D P x z u v f hg ht hd))

/-- Only low-height representatives. No table, fractional-linear change
of coordinates or bound for the resulting parametrization is an input. -/
def SectionGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    [Algebra ℚ D] [IsScalarTower ℚ AA D] (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 0 → PlaneOrbit P →
    P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l →
    ∀ t : D, Transcendental AA t → AA⟮t⟯ = ⊤ → u ∈ ℚ⟮t⟯ → v ∈ ℚ⟮t⟯ →
      Representatives u v t l

theorem SectionGeometry.param (h : SectionGeometry) : ParameterBound := by
  intro D _ _ _ P x z u v l f hg ho hd hl
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap AA D).injective
  obtain ⟨t,htr,hgen,hu,hv,du,dv,ht⟩ := f.chartPair hg ho hd
  exact coordinates_of_representatives f ht hd hl htr hgen hu hv du dv
    (h D P x z u v l f hg ho hd hl t htr hgen hu hv)

theorem integer_height_of_sections (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (sections : SectionGeometry) (poles : PoleGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_frames hp abc mit boundary sections.param poles.frame z hz hne

#print axioms PoleGeometry.frame
#print axioms SectionGeometry.param
#print axioms integer_height_of_sections
end
end Buchi.S4
