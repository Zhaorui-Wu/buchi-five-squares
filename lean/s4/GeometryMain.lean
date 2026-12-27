import WindowBranches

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

/-- Only one primitive direction needs to separate the boundary. -/
def BoundarySelection : Prop :=
  ∀ (Y : Roots) (H : ℕ), RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ (E : Type) [Field E] [CharZero E] (a : Fin 5 → E), CurveRoom a Y H →
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ Transcendental ℤ (a i) ∧
    let K := ℚ⟮a i⟯
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ U (16*M) ∧ K⟮Z t (restrictCoords K a)⟯ = ⊤ ∧
      ∀ P : Plane, Projected a Y H i t P →
        ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D] (u v : D),
          PointedPlane P (Y i) (Z t (fun j => (Y j:ℤ))) u v →
          genusImpl AA D = 0 → PlaneOrbit P

def ParameterBound : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 0 → PlaneOrbit P →
    P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l → ShortParam u v l

/-- Control specialization only for the chosen field and marked model,
not for arbitrary extraneous enlargements of the field of definition. -/
def ArithmeticMark (P : Plane) (x z : ℤ) (u v : D) (l : ℝ) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (m : Mark AA D),
    finrank ℚ E ≤ 6*B ∧ m.q.valuationIdentity v < 0 ∧
    PlaneMark P u v l m ∧ MarkFormula E P u v m ∧
    ∀ (e : D →ₐ[AA] LaurentSeries AA) (r w : PowerSeries AA),
      PhysicalChart x z u v e → TwoRoots e m r w → ¬ Wild E r w l

def MarkBound : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 1 → P.degreeOf 0 = P.totalDegree →
    P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l → ArithmeticMark P x z u v l

theorem WindowModel.exclude {Y H i t} (h : WindowModel Y H i t P u v)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (para : ParameterBound) (mark : MarkBound) (ho : genusImpl AA D = 0 → PlaneOrbit P) :
    False := by
  rcases h.point.genus with hg|hg
  · have hc : 1 + coeffLogSup P ≤ L (Real.log H) :=
      (le_add_of_nonneg_right (by positivity)).trans h.room
    have hs := para D P _ _ u v _ h.point hg (ho hg) h.degree hc
    exact h.large.not_gt (h.point.shortWindow abc mit h.degree hc (ho hg) hs h.dominates)
  · obtain ⟨b,_,hz,_,ht,hd,hL,hf,_⟩ := h.marked hg
    obtain ⟨E,_,m,hE,hp,hm,hform,hs⟩ := mark D _ _ _ _ _ _ hf hg ht hd hL
    obtain ⟨e,r,w,he,hr,hw⟩ :=
      hf.forces_wild mit ht hd hL hz hg h.large m hp hm hform hE
    exact hs e r w he hr hw

/-- The three arithmetic inputs are the statements from MIT. The final
three premises are local goals, not imported results or axioms. -/
theorem integer_height_of_geometry (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BoundarySelection) (para : ParameterBound) (mark : MarkBound)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 := by
  by_contra hbig
  obtain ⟨Y,H,hY,hn,hh⟩ := orient_big hz hne hbig
  obtain ⟨E,field,char,a,c⟩ := large_curve_room hp hY hh
  obtain ⟨i,hi,hx,t,ht,hu,hgen,hb⟩ := boundary Y H hY hn hh E a c
  obtain ⟨F,hf,hl⟩ := c.planesRoom i hi t ht hu
  have p := hf.toLow hh mit
  obtain ⟨D,_,_,_,u,v,h⟩ := pointed_of_low p hx
  have hmodel : WindowModel Y H i t F u v :=
    ⟨hY,hn,hh,hi,ht,hu,⟨E,field,char,a,c,hx,hgen,p⟩,h,p.positive,p.degree,hl,p.dominates⟩
  exact hmodel.exclude abc mit para mark (hb F hf D u v h)

#print axioms WindowModel.exclude
#print axioms integer_height_of_geometry
end
end Buchi.S4
