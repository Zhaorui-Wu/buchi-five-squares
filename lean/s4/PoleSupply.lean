import PoleGeometric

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


theorem GeometricCharts.supply (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hs : GeometricCharts P u v) : ChartSupply P u v := by
  intro L _ hL
  let J := {p : valuationSubringInProof AA D | Special v L P p}
  let _ : Fintype J := (exceptional_finite v ((polarDet P L).map L.val.toRingHom)).fintype
  choose b hb using fun p : J => hs L hL p.val p.property
  obtain ⟨F,_,_,_,_,φ,hc,ha⟩ := pole_common_field L (fun p => (b p).ordinate)
    (fun p => (b p).origin) (fun p => ChartAt.smallField h ht hd (hb p))
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,φ,?_⟩
  intro p hp
  let i : J := ⟨p,hp⟩
  exact poleLiftChart φ (hb i) (hc i) (ha i)

theorem PointedPlane.poleBranches (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hs : GeometricCharts P u v) (hj : JetEstimate P u v) :
    PoleBranches P u v := by
  have hc := hs.supply h ht hd
  obtain ⟨L,F,_,hL,hF,hfix⟩ := h.anchor ht hd hc
  exact poleBranches_iff_two.mpr ⟨L,F,inferInstance,hL,hF,
    resolved_of_charts h ht hd hfix hF hc hj⟩

#print axioms GeometricCharts.supply
#print axioms PointedPlane.poleBranches
end
end Buchi.S4
