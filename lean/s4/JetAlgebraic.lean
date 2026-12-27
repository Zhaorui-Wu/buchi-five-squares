import Mathlib

namespace Buchi.S4
open Polynomial

/-- A series satisfying a monic equation with constant coefficients
is algebraic over the coefficient field. -/
theorem series_algebraic {K : Type} [Field K] {n : ℕ} (f : PowerSeries K) (a : Fin n → K)
    (he : f^n + ∑ i : Fin n, PowerSeries.C (a i) * f^i.val = 0) :
    IsAlgebraic K f := by
  refine ⟨_, (monic_X_pow_add (degree_sum_fin_lt a)).ne_zero, ?_⟩
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  exact he

#print axioms series_algebraic
end Buchi.S4
