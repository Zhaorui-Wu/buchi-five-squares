import FrameChart
import PhysicalUnique
import BoundaryRoute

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

def BranchGeometry : Prop :=
  ∀ (Y : Roots) (H : ℕ), RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ (E : Type) [Field E] [CharZero E] (a : Fin 5 → E), CurveRoom a Y H →
    ActualBoundary a Y H

def FrameGeometry : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l → Framed P u v l

theorem BranchGeometry.select (b : BranchGeometry) : BoundarySelection := by
  intro Y H hY hn hh E _ _ a c
  exact c.boundaryRoute (b Y H hY hn hh E a c)

theorem FrameGeometry.bound (g : FrameGeometry) : MarkBound := by
  intro D _ _ _ P x z u v l h hg ht hd hl
  obtain ⟨e,he⟩ := h.chart
  obtain ⟨E,_,m,hE,hp,hm,hf,hn⟩ := h.framed_at ht hd hl (g D P x z u v l h hg ht hd hl) he
  refine ⟨E,inferInstance,m,hE,hp,hm,hf,?_⟩
  intro f r w hF ht'
  have : e = f := h.unique_chart he hF
  subst f
  exact hn r w ht'

/-- A geometric reduction with no independent condition on either
radical field, on the arithmetic of specializations or on its basis. -/
theorem integer_height_of_frames (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (para : ParameterBound) (frame : FrameGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_geometry hp abc mit boundary.select para frame.bound z hz hne

#print axioms FrameGeometry.bound
#print axioms integer_height_of_frames
end
end Buchi.S4
