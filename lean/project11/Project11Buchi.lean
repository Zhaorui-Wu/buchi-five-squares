import BuchiReduction
import Project11Prime

/-! Public statements for the original signed integer problem.
No input concerning the geometry of the solution or any extension of
the five squares occurs in these theorems. -/
namespace Buchi
open S4.Window S5

theorem height_bound : HeightBound (tower 216) :=
  Project11.applyThree fun abc mit primes => height_from_arithmetic primes abc mit

theorem integer_height (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  height_bound z hz hne

theorem effective_finiteness (z : Fin 5 → ℤ) :
    z ∈ exceptions (tower 216) ↔ BuchiFive z ∧ ¬ Consecutive z :=
  mem_exceptions height_bound z

theorem effective_length {z : ℕ → ℤ} {n : ℕ} (hz : Sequence z n)
    (hn : 2 * tower 216 + 1 ≤ n) : TrivialSequence z n :=
  length_of_height height_bound (tower_ge_two 216) hz hn

#print axioms integer_height
#print axioms effective_finiteness
#print axioms effective_length
end Buchi
