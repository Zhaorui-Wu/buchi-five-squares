import TraceFromRRDivisor

open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K]

/-- One majorant for all coefficients of a bivariate polynomial,
with mass measured in the absolute number-field normalization. -/
def BiBound (F : K[X][X]) (H : ℝ) : Prop :=
  ∃ u : Place K → ℝ, Effective u H ∧ ∀ p i j, v p ((F.coeff i).coeff j) ≤ u p

end Buchi.S4.Window.NF.RR.JD
