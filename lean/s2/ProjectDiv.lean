import Mathlib

namespace Buchi.S2
open MvPolynomial

/-- Divisibility of rational equations descends along a field extension.
A linear retraction on coefficients commutes with multiplication by any
rational polynomial; multiplicativity of the retraction is not needed. -/
theorem project_div {K : Type} [Field K] [CharZero K] {F G : MvPolynomial (Fin 2) ℚ}
    (h : MvPolynomial.map (algebraMap ℚ K) G ∣ MvPolynomial.map (algebraMap ℚ K) F) :
    G ∣ F := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
  have hr' (x : ℚ) : r (algebraMap ℚ K x) = x :=
    LinearMap.congr_fun hr x
  have hmul (x : ℚ) (y : K) : r (algebraMap ℚ K x * y) = x * r y := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  refine ⟨AddMonoidAlgebra.map r.toAddMonoidHom H, ?_⟩
  ext m
  have hm := congrArg (fun P : MvPolynomial (Fin 2) K => r (P.coeff m)) hH
  simp only [coeff_map, coeff_mul, hr', map_sum, hmul] at hm
  rw [coeff_mul]
  exact hm

#print axioms project_div
end Buchi.S2
