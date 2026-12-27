import PoleCharts

open AlgebraicFunctionFields.V
namespace Buchi.S4

/-- A positive-order function may be used as a pure power of a local
    parameter in an order-preserving Laurent expansion. -/
def Uniformizable (k D : Type) [Field k] [Field D] [Algebra k D] : Prop :=
  ∀ (p : valuationSubringInProof k D) (w : D), 0 < p.valuationIdentity w →
    ∃ ι : D →ₐ[k] LaurentSeries k,
      (∀ a ≠ 0, (ι a).order = p.valuationIdentity a) ∧
      ι w = HahnSeries.ofPowerSeries ℤ k (PowerSeries.X^(p.valuationIdentity w).toNat)

end Buchi.S4
