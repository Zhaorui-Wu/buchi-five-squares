import Mathlib

namespace Buchi.S9

abbrev Box {ι : Type*} (a : ι → ℕ) := ∀ i, Fin (a i)

def W {ι : Type*} [Fintype ι] (v e : ι → ℕ) : ℕ := ∑ i, v i * e i

end Buchi.S9
