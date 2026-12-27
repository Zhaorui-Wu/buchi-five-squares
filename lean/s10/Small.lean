import Mathlib.Data.Finsupp.Weight

namespace Buchi.S10

variable {ι : Type}

/-- The exponent vectors in a weighted simplex of integral radius `d`. -/
def small (w : ι → ℕ) (d : ℕ) := {u : ι →₀ ℕ // Finsupp.weight w u ≤ d}

theorem small_finite [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) :
    Finite (small w d) :=
  (Finsupp.finite_of_nat_weight_le w (fun i => (hw i).ne') d).to_subtype

end Buchi.S10
