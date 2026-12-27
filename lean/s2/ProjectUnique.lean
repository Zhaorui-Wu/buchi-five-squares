import Mathlib

open MvPolynomial

namespace Buchi.S2

/-- At a point where one partial derivative is nonzero, all irreducible
factors through the point represent the same component. -/
theorem project_unique {K : Type} [Field K] {F G H : MvPolynomial (Fin 2) K}
    {v : Fin 2 → K} (hf : eval v (pderiv 0 F) ≠ 0)
    (hg : Irreducible G) (hh : Irreducible H) (dg : G ∣ F) (dh : H ∣ F)
    (eg : eval v G = 0) (eh : eval v H = 0) : Associated G H := by
  obtain ⟨Q, rfl⟩ := dh
  rcases hg.prime.dvd_or_dvd dg with h | h
  · exact hg.associated_of_dvd hh h
  · obtain ⟨U, rfl⟩ := h
    apply False.elim ∘ hf
    rw [pderiv_mul]
    simp [eg, eh]

#print axioms project_unique

end Buchi.S2
