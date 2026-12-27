import Project11Buchi

/-! Standalone interface check. The type of each theorem below uses only
standard mathematical notation; the proof is the linked result itself.
In particular, neither "nontrivial" nor the spelling of the tower is left
to an opaque project-specific definition. -/
namespace Buchi.Audit

-- Avoid asking the kernel to normalize a closed power tower.
private theorem raw (k : ℕ) (z : Fin 5 → ℤ)
    (h : ∀ i, (z i).natAbs < S4.Window.tower k) :
    ∀ i, (z i).natAbs < 2 ^ (2 ^ (2 ^ k : ℕ) : ℕ) := h

private theorem unraw (k n : ℕ) (h : 2 * 2 ^ (2 ^ (2 ^ k : ℕ) : ℕ) + 1 ≤ n) :
    2 * S4.Window.tower k + 1 ≤ n := h

theorem signed_height (z : Fin 5 → ℤ)
    (h0 : z 2 ^ 2 - 2 * z 1 ^ 2 + z 0 ^ 2 = 2)
    (h1 : z 3 ^ 2 - 2 * z 2 ^ 2 + z 1 ^ 2 = 2)
    (h2 : z 4 ^ 2 - 2 * z 3 ^ 2 + z 2 ^ 2 = 2)
    (hne : ¬ ∃ v : ℤ, ∀ i : Fin 5, z i ^ 2 = (v + (i.val : ℤ)) ^ 2) :
    ∀ i, (z i).natAbs < 2 ^ (2 ^ (2 ^ 216 : ℕ) : ℕ) :=
  raw 216 z (Buchi.integer_height z ⟨h0, h1, h2⟩ hne)

theorem finite_exceptions :
    ∃ S : Finset (Fin 5 → ℤ), ∀ z : Fin 5 → ℤ, z ∈ S ↔
      (z 2 ^ 2 - 2 * z 1 ^ 2 + z 0 ^ 2 = 2 ∧
       z 3 ^ 2 - 2 * z 2 ^ 2 + z 1 ^ 2 = 2 ∧
       z 4 ^ 2 - 2 * z 3 ^ 2 + z 2 ^ 2 = 2) ∧
      ¬ ∃ v : ℤ, ∀ i : Fin 5, z i ^ 2 = (v + (i.val : ℤ)) ^ 2 :=
  ⟨_, Buchi.effective_finiteness⟩

theorem length_bound (z : ℕ → ℤ) (n : ℕ)
    (h : ∀ i, i + 2 < n → z (i+2) ^ 2 - 2 * z (i+1) ^ 2 + z i ^ 2 = 2)
    (hn : 2 * 2 ^ (2 ^ (2 ^ 216 : ℕ) : ℕ) + 1 ≤ n) :
    ∃ v : ℤ, ∀ i < n, z i ^ 2 = (v + (i : ℤ)) ^ 2 :=
  Buchi.effective_length h (unraw 216 n hn)

#print axioms signed_height
#print axioms finite_exceptions
#print axioms length_bound
end Buchi.Audit
