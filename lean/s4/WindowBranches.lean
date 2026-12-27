import RootObstruction
import ParamPrimitiveLow
import ParamPrimitiveFromPlane
import TraceFromRRPointed

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param Module

/-- It suffices to have one of the two quantitative parametrizations. -/
def ShortParam (u v : D) (l : ℝ) : Prop :=
  ∃ t : D, Transcendental AA t ∧ AA⟮t⟯ = ⊤ ∧
    ((IntegralCoordinate l t u ∧ IntegralCoordinate l t v) ∨
     (PoulakisCoordinate l t u ∧ PoulakisCoordinate l t v))

def HasMark (P : Plane) (u v : D) (l : ℝ) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (m : Mark AA D),
    finrank ℚ E ≤ 6*B ∧ m.q.valuationIdentity v < 0 ∧
    PlaneMark P u v l m ∧ MarkFormula E P u v m

def WildMark (P : Plane) (x z : ℤ) (u v : D) (l : ℝ) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (m : Mark AA D),
    finrank ℚ E ≤ 6*B ∧ m.q.valuationIdentity v < 0 ∧
    PlaneMark P u v l m ∧ MarkFormula E P u v m ∧
    ∃ (e : D →ₐ[AA] LaurentSeries AA) (r w : PowerSeries AA),
      PhysicalChart x z u v e ∧ TwoRoots e m r w ∧ Wild E r w l

theorem PointedPlane.shortWindow {H : ℕ}
    (h : PointedPlane P x z u v) (abc : AbcInequalityRationals.Statement)
    (mit : MordellPlaneCurves.Statement) (hn : P.totalDegree ≤ B)
    (hc : 1 + coeffLogSup P ≤ L (Real.log H)) (ho : PlaneOrbit P)
    (hp : ShortParam u v (L (Real.log H))) (hz : (H:ℤ) ≤ z) : H < tower 216 := by
  obtain ⟨t,ht,hgen,⟨hu,hv⟩|⟨hu,hv⟩⟩ := hp
  · exact h.integralOrbitWindow abc mit hn ho ht hgen hu hv hz
  · exact h.poulakisOrbitWindow abc mit hn (by linarith only [hc]) ho ht hgen hu hv hz

theorem PointedPlane.wild_or_missing {H : ℕ} (h : PointedPlane P x z u v)
    (mit : MordellPlaneCurves.Statement) (htop : P.degreeOf 0 = P.totalDegree)
    (hd : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ L (Real.log H))
    (hH : (H:ℤ) ≤ z) (hg : genusImpl AA D = 1) (hh : tower 216 ≤ H) :
    ¬ HasMark P u v (L (Real.log H)) ∨ WildMark P x z u v (L (Real.log H)) := by
  apply or_iff_not_imp_left.mpr
  intro hnot
  obtain ⟨E,f,m,hE,hp,hm,hf⟩ := Classical.byContradiction hnot
  exact ⟨E,f,m,hE,hp,hm,hf,h.forces_wild mit htop hd hL hH hg hh m hp hm hf hE⟩

#print axioms PointedPlane.wild_or_missing
#print axioms PointedPlane.shortWindow
end
end Buchi.S4
