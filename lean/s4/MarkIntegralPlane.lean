import MarkIntegralGeometry
import SpecializeTracePlane

open AlgebraicFunctionFields.V Polynomial Module
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {n : ℕ} {A : ℤ} {l : ℝ}
  {E : IntermediateField ℚ AA} [NumberField E] {K F : Type} [Field K]
  [Algebra (Polynomial AA) K] [IsFractionRing (Polynomial AA) K]
  [Field F] [Algebra AA F] [Algebra (Polynomial AA) F] [Algebra K F]
  [IsScalarTower (Polynomial AA) K F] [submoduleInProof_4 AA F]

/-- The mark is based at a pole of the projection. Thus the integral
    norm calculation does not require a separate integrality hypothesis. -/
theorem markedNormAtPole [Algebra.IsSeparable K F] {a x f : F} {u b : AA} {D : Mark AA F}
    (ha : Small D.a (24*B) ((B:ℝ)^70*l))
    (hx : D.x = algebraMap AA F u * f + algebraMap AA F b)
    (hu : Small u (24*B) ((B:ℝ)^70*l)) (hb : Small b (24*B) ((B:ℝ)^70*l))
    (q : Fin n → Polynomial ℤ) (N : Fin n → Polynomial E)
    (hE : finrank ℚ E ≤ 24*B) (hn : n ≤ B) (hn' : 0 < n) (hl : 1 ≤ l)
    (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (hN : NumeratorData N l) (v : Basis (Fin n) K F) (hv : ∀ i, v i = ((A:F)*x)^i.val)
    (hev : ∀ p, algebraMap (Polynomial AA) F p = Polynomial.aeval a p)
    (hp : D.q.valuationIdentity a < 0)
    (hy : (A:F)*x^n + ∑ i : Fin n, Polynomial.aeval a (q i) * x^i.val = 0)
    (he : Polynomial.aeval a ((planeGram (scaledOver E A q)).det.map E.val.toRingHom) * f =
      ∑ i : Fin n, Polynomial.aeval a ((N i).map E.val.toRingHom) * ((A:F)*x)^i.val) :
    MarkedNorm a D l :=
  markedNormOfPlane ha hx hu hb q N hE hn hn' hl hq hA hc hN v hv hev
    (D.affine_integral hev hp hx) hy he

#print axioms markedNormAtPole
end Buchi.S4.Window.NF
