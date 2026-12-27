import PoleChoose
import PoleAnchor

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {q : valuationSubringInProof AA D}


open scoped Classical

theorem resolved_of_charts (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hf : FixedPole E u v q) (hE : finrank ℚ E ≤ B)
    (hs : ChartSupply P u v) (hj : JetEstimate P u v) : Resolved P u v q E 2 := by
  obtain ⟨L,_,_,_,_,φ,hc⟩ := hs E hE
  let J := {p : valuationSubringInProof AA D | Special v E P p}
  let _ : Fintype J := (exceptional_finite v ((polarDet P E).map E.val.toRingHom)).fintype
  choose b he hα hb using fun p : J => (hc p.val p.property).elim fun b h' =>
    ChartAt.toRow h ht hd h' q
  let W := J × (L ≃ₐ[E] L)
  let c (i : W) := (b i.1).conj i.2
  have hr (i : W) : (c i).Realized φ v ((planeA P:D)*u) q 2 (4*B^2+8)
      (P.degreeOf 0) (polarDet P E) :=
    hf.realized h (b := b i.1) ⟨i.1.val,hb i.1⟩ i.2
  have hc' (i : W) := (b i.1).conj_origin i.2 (polarDet P E) (hα i.1)
  refine ⟨L,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,c,
    4*B^2+8,φ,rfl,orbit_closed b,fun i => he i.1,hc',hr,?_,?_⟩
  · intro p hp
    let i : J := ⟨p,hp⟩
    refine ⟨(i,1),?_⟩
    dsimp only [c]
    rw [Row_identity]
    exact hb i
  · intro i
    exact hj E L φ q (c i) (he i.1).1 (he i.1).2 (hc' i) (hr i)

#print axioms resolved_of_charts
end
end Buchi.S4
