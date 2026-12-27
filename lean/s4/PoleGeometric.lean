import PoleResolved
import PoleFiniteOrbit
import PoleCommonField
import PoleLiftChart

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


def GeometricCharts (P : Plane) (u v : D) : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E], finrank ℚ E ≤ B →
    ∀ p, Special v E P p → ∃ b : Row AA, ChartAt P u v (AlgHom.id (↥E) AA) p b

omit [NumberField E] in
theorem ChartAt.smallField (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    {p : valuationSubringInProof AA D} {b : Row AA}
    (hb : ChartAt P u v (AlgHom.id (↥E) AA) p b) :
    FiniteDimensional ℚ (poleOrbitField b.ordinate) := by
  obtain ⟨ι,_,hv,hu,_⟩ := hb
  have hh : b.extend (AlgHom.id (↥E) AA).toRingHom = b := by
    obtain ⟨w,r,s,f⟩ := b
    cases w <;> simp [Row.extend]
  rw [hh] at hv hu
  cases he : b.origin with
  | none =>
    simp only [Row.abscissa,Row.scale,he,Option.elim_none,map_one] at hv hu
    obtain ⟨U,_,ho⟩ := h.pole_orbit_roots ht hd ι b.e hv _ hu
    exact (poleOrbit_degree _ U ho).1
  | some α =>
    simp only [Row.abscissa,Row.scale,he,Option.elim_some,map_one,one_mul] at hv hu
    obtain ⟨U,ho⟩ := h.finite_orbit_roots ht ι α b.e hv.symm _ hu
    exact (poleOrbit_degree _ U ho).1

#print axioms ChartAt.smallField
end
end Buchi.S4
