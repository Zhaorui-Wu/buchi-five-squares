import PhysicalFrame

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

def SplitFrame.split (f : SplitFrame E P u v m l 70) (hl : 1 ≤ l) :
    SplitData E m l :=
  ⟨f.a,f.b,f.ca,f.cb,embedBound _ hl f.deg f.ha,embedBound _ hl f.deg f.hb,
    f.gen,f.spans,f.height⟩

omit [submoduleInProof_4 AA D] in
theorem SplitFrame.formula (f : SplitFrame E P u v m l 70) :
    MarkFormula E P u v m :=
  ⟨by rw [← f.ca]; exact (f.a:E).property, f.N,f.α,f.β,f.valX⟩

omit [submoduleInProof_4 AA D] in
theorem SplitFrame.plane (f : SplitFrame E P u v m l 70) : PlaneMark P u v l m := by
  have h : finrank ℚ E ≤ 24 * B := f.deg.trans (Nat.mul_le_mul_right _ (by decide))
  exact ⟨E,inferInstance,f.N,f.α,f.β,h,f.valN,⟨E,inferInstance,f.a,f.ca,h,f.ha⟩,
    ⟨E,inferInstance,f.α,rfl,h,f.hα⟩,⟨E,inferInstance,f.β,rfl,h,f.hβ⟩,f.valX⟩

theorem SplitFrame.tame (f : SplitFrame E P u v m l 70)
    (h : PointedPlane P x z u v) (htop : P.degreeOf 0 = P.totalDegree)
    (hd : P.totalDegree ≤ B) (hL : 1 + coeffLogSup P ≤ l)
    (hp : m.q.valuationIdentity v < 0)
    (hy : letI : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
          m.y ∈ E⟮u,v⟯)
    (he : PhysicalChart x z u v e) (ht : TwoRoots e m r w)
    (hx : physicalX m r * (physicalX m r - m.a) ≠ 0) : ¬ Wild E r w l := by
  obtain ⟨hl,_,_⟩ := planeHeight P hL
  exact f.formula.tame_denominator he ht (f.split hl) hl (he.fixed_rational hy)
    (h.markedNorm htop hd hL hp f.plane) hx

#print axioms SplitFrame.tame
end
end Buchi.S4
