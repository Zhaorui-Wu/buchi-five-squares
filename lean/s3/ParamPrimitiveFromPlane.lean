import ParamFromPlane
import ParamPrimitiveOrbit

/-! The integral parametrization of a pointed rational plane curve.
No coefficients of a parametrization need to be supplied. -/

open IntermediateField Buchi.S3.Param Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4
local notation "KA" => AlgebraicNumbers
local notation "LS" => LaurentSeries KA
variable {D : Type} [Field D] [Algebra KA D] [submoduleInProof_4 KA D]
  {P : Binary} {x z : ℤ} {u v : D}

private theorem chartData (s : PowerSeries ℚ) (hs : s.constantCoeff = (x:ℚ)) :
    0 ≤ (rationalGerm s).order ∧ (rationalGerm s).coeff 0 = (x:KA) := by
  let f := PowerSeries.map (algebraMap ℚ KA) s
  change 0 ≤ (f : LS).order ∧ (f : LS).coeff 0 = _
  constructor
  · by_contra! ht
    have h : (f : LS).coeff (f : LS).order = 0 := by
      rw [PowerSeries.coeff_coe, ite_eq_left ht]
    rw [HahnSeries.coeff_order_eq_zero.mp h, HahnSeries.order_zero] at ht
    exact lt_irrefl _ ht
  · rw [PowerSeries.coeff_coe]
    simp [f, PowerSeries.coeff_zero_eq_constantCoeff, hs]

/-- The distinguished integral point has preimage [1:0] in the normalized
chart. This chart is not claimed to have small coefficient height. -/
theorem PointedPlane.primitiveAtInfinity (h : PointedPlane P x z u v)
    (hg : genusImpl KA D = 0) (hinf : NoRationalInfinity P) :
    ∃ (t : D) (W U V : Binary), Transcendental KA t ∧ KA⟮t⟯ = ⊤ ∧
      PrimitiveMap W U V t ![u,v] ∧ W.IsHomogeneous P.totalDegree ∧
      U.IsHomogeneous P.totalDegree ∧ V.IsHomogeneous P.totalDegree ∧
      GeometricPoles P W U V ∧ MvPolynomial.eval ![1,0] W ≠ 0 ∧
      x * MvPolynomial.eval ![1,0] W = MvPolynomial.eval ![1,0] U ∧
      z * MvPolynomial.eval ![1,0] W = MvPolynomial.eval ![1,0] V := by
  obtain ⟨e,t,A,he,htop,ht,hg'⟩ := h.graph hg
  obtain ⟨W,U,V,hm,hW,hU,hV,hp⟩ := hg'.exactDegree h.irreducible hinf h.gen htop
  obtain ⟨⟨s,hu,hs⟩,hv⟩ := he
  have hu' := chartData s hs
  have hv' := chartData (x := z) (PowerSeries.C (z:ℚ)+PowerSeries.X) (by simp)
  rw [← hu] at hu'
  rw [← hv] at hv'
  refine ⟨t,W,U,V,hg'.1,htop,hm,hW,hU,hV,hp,
    hm.atPole e (by rw [ht]; decide) ?_ hu'.2 hv'.2 hinf hp hW hU hV⟩
  intro i
  fin_cases i
  · exact hu'.1
  · exact hv'.1

#print axioms PointedPlane.primitiveAtInfinity
end Buchi.S4
