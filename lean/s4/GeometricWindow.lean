import GeometricHeight
import GeometricGerm
import GenusZeroDegree
import ProjectionRoom
import ProjectReduction

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice

/-- Data attached to the original five coordinates. Keep the projection
parameter, primitivity and the entire unsheared model for the boundary argument. -/
structure WindowModel (Y : Roots) (H : ℕ) (i : Fin 5) (t : ℕ) (P : Plane) (u v : D) : Prop where
  roots : RootBounds Y H
  nontriv : ¬ NatConsecutive Y
  large : tower 216 ≤ H
  index : i = 0 ∨ i = 1
  pos : 1 ≤ t
  bound : t ≤ U (16*M)
  curve : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (a : Fin 5 → E),
    CurveRoom a Y H ∧ Transcendental ℤ (a i) ∧
    (let K := ℚ⟮a i⟯; K⟮Z t (restrictCoords K a)⟯ = ⊤) ∧ LowPlane a Y H i t P
  point : PointedPlane P (Y i) (Z t (fun j => (Y j:ℤ))) u v
  positive : 0 < P.totalDegree
  degree : P.totalDegree ≤ B
  room : 1 + coeffLogSup P + 3*(B:ℝ)^2 ≤ L (Real.log H)
  dominates : (H:ℤ) ≤ Z t (fun j => (Y j:ℤ))

variable {Y : Roots} {H t : ℕ} {i : Fin 5}

def MarkedFrame (P : Plane) (x z : ℤ) (H : ℕ) (u v : D) : Prop :=
  ∃ b : ℕ, b ≤ P.totalDegree+1 ∧
    let Q := planeFrame b P
    let w := v+(b:D)*u
    let j := z+(b:ℤ)*x
    (H:ℤ) ≤ j ∧ Q.totalDegree = P.totalDegree ∧ Q.degreeOf 0 = Q.totalDegree ∧
    Q.totalDegree ≤ B ∧ 1 + coeffLogSup Q ≤ L (Real.log H) ∧
    PointedPlane Q x j u w ∧
    Module.finrank AA⟮w⟯ D = Q.totalDegree ∧
    ∃ (m : Mark AA D) (ι : D →+* LaurentSeries AA) (s : PowerSeries ℚ),
      ι u = rationalGerm s ∧ s.constantCoeff = x ∧ LocalRadicals w j m ι

theorem WindowModel.marked (h : WindowModel Y H i t P u v) (hg : genusImpl AA D = 1) :
    MarkedFrame P (Y i) (Z t (fun j => (Y j:ℤ))) H u v := by
  obtain ⟨b,hb,hd,he,hf⟩ := h.point.reframe
  have ht := hd.trans he.symm
  obtain ⟨_,_,hr,_⟩ := hf.power ht
  have hl := frame_height_window h.degree h.room hb he h.positive
  exact ⟨b,hb,h.dominates.trans (le_add_of_nonneg_right (by positivity)),he,ht,
    he.trans_le h.degree,hl,hf,hr.trans ht,hf.localRadicals hg⟩

#print axioms WindowModel.marked
end
end Buchi.S4
