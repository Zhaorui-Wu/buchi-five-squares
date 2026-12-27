import FrameToPoint

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

/-- A purely geometric input with quantitative coefficients. The
ordinate need only be defined over the same field; no bound on its
coefficients or on the coordinates at the physical point is used. -/
def Framed (P : Plane) (u v : D) (l : ℝ) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (m : Mark AA D),
    m.q.valuationIdentity v < 0 ∧ Nonempty (SplitFrame E P u v m l 69) ∧
    (letI : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
     m.y ∈ E⟮u,v⟯)

theorem PointedPlane.framed_at (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ l)
    (hf : Framed P u v l) (he : PhysicalChart x z u v e) :
    ∃ (E : IntermediateField ℚ AA) (_ : NumberField E) (m : Mark AA D),
      finrank ℚ E ≤ 6*B ∧ m.q.valuationIdentity v < 0 ∧
      PlaneMark P u v l m ∧ MarkFormula E P u v m ∧
      ∀ r w, TwoRoots e m r w → ¬ Wild E r w l := by
  obtain ⟨E,_,m,hp,⟨f⟩,hy⟩ := hf
  obtain ⟨hl,_,_⟩ := planeHeight P hL
  obtain ⟨M,hc,hr⟩ := physical_rotate e m
  have hc' : Nonempty (SplitFrame E P u v M l 70) ∧ M.q = m.q ∧ M.y = m.y := by
    rcases hc with rfl|rfl|rfl
    · exact ⟨⟨f.enlarge hl⟩,rfl,rfl⟩
    · exact ⟨⟨f.swap hl⟩,rfl,rfl⟩
    · exact ⟨⟨f.rotate hl⟩,rfl,rfl⟩
  obtain ⟨⟨g⟩,hq,hY⟩ := hc'
  have hM : M.q.valuationIdentity v < 0 := by rw [hq]; exact hp
  exact ⟨E,inferInstance,M,g.deg,hM,g.plane,g.formula,
    fun r w ht => g.tame h htop hd hL hM (by rw [hY]; exact hy) he ht (hr r w ht)⟩

#print axioms PointedPlane.framed_at
end
end Buchi.S4
