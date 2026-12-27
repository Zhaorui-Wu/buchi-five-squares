import PoleCharts

open AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window.NF.RR
namespace Buchi.S4

local notation "AA" => AlgebraicNumbers

/-- Descend a normalized chart to the field containing its origin and
all ordinate coefficients. The Laurent embedding is unchanged. -/
theorem poleLiftChart {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {P : MvPolynomial (Fin 2) ℤ} {u v : D} {p : valuationSubringInProof AA D}
    {E : IntermediateField ℚ AA} {K : Type} [Field K] [Algebra E K]
    (φ : K →ₐ[E] AA) {b : Row AA}
    (hb : ChartAt P u v (AlgHom.id (↥E) AA) p b)
    (hc : ∀ n, ∃ c, φ c = PowerSeries.coeff n b.ordinate)
    (ha : ∀ z, b.origin = some z → ∃ c, φ c = z) :
    ∃ r : Row K, ChartAt P u v φ p r := by
  choose c hc using hc
  have hs : PowerSeries.map φ.toRingHom (PowerSeries.mk c) = b.ordinate := by
    ext n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
    exact hc n
  obtain ⟨o,ho⟩ : ∃ o : Option K, o.map φ.toRingHom = b.origin := by
    cases h : b.origin with
    | none => exact ⟨none,rfl⟩
    | some z =>
      obtain ⟨a,ha⟩ := ha z h
      exact ⟨some a,congrArg some ha⟩
  let r : Row K := ⟨o,b.e,b.order,PowerSeries.mk c⟩
  have hr : r.extend φ.toRingHom = b.extend (AlgHom.id (↥E) AA).toRingHom := by
    change Row.mk (o.map φ.toRingHom) _ _ (PowerSeries.map φ.toRingHom (PowerSeries.mk c)) =
      Row.mk (b.origin.map id) _ _ (PowerSeries.map (RingHom.id AA) b.ordinate)
    rw [ho,hs,Option.map_id_fun,PowerSeries.map_id]
    rfl
  obtain ⟨ι,hi,hx,hy,hb⟩ := hb
  refine ⟨r,ι,hi,by rw [hr]; exact hx,by rw [hr]; exact hy,?_⟩
  rw [← ho] at hb
  unfold r
  cases o with
  | none => exact hb
  | some a =>
    refine ⟨hb.1,hb.2.1,?_⟩
    apply φ.injective
    change φ (Polynomial.aeval a (polarDet P E)) = φ 0
    rw [← Polynomial.aeval_algHom_apply φ,map_zero]
    exact hb.2.2

#print axioms poleLiftChart
end Buchi.S4
