import Mathlib

namespace Buchi.S4

/-- A power series algebraic over its coefficient field is constant:
its constant term is a root of its minimal polynomial in the base field. -/
theorem series_constant {K : Type} [Field K] (f : PowerSeries K) (h : IsAlgebraic K f) :
    f = PowerSeries.C f.constantCoeff := by
  let c : PowerSeries K →ₐ[K] K :=
    { PowerSeries.constantCoeff with commutes' := fun a => PowerSeries.constantCoeff_C a }
  have hc : (minpoly K f).IsRoot (c f) := by
    rw [Polynomial.IsRoot,← Polynomial.coe_aeval_eq_eval,Polynomial.aeval_algHom_apply c,
      minpoly.aeval,map_zero]
  exact (minpoly.root h.isIntegral hc).symm

#print axioms series_constant
end Buchi.S4
