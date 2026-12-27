import Mathlib

/-! The only denominators inverted on extending coefficients to ℚ
are nonzero integer constants. A positive-degree irreducible polynomial
generates a prime ideal disjoint from all these denominators. -/

open MvPolynomial
open scoped nonZeroDivisors
namespace Buchi.S2
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem project_irred_Q {F : MvPolynomial (Fin 2) ℤ}
    (hi : Irreducible F) (hd : 0 < F.totalDegree) :
    Irreducible (MvPolynomial.map (algebraMap ℤ ℚ) F) := by
  let M := ℤ⁰.map (MvPolynomial.C (σ := Fin 2))
  have hs : Disjoint (M : Set (MvPolynomial (Fin 2) ℤ)) ↑(Ideal.span {F}) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ h
    obtain ⟨b,_,he⟩ := (dvd_C_iff_exists (nonZeroDivisors.ne_zero ha)).mp
      (Ideal.mem_span_singleton.mp h)
    rw [he,totalDegree_C] at hd
    exact hd.false
  have hp := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial (Fin 2) ℚ)
    (Ideal.span {F}) ((Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime) hs
  rw [Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_def] at hp
  have hn : MvPolynomial.map (algebraMap ℤ ℚ) F ≠ 0 :=
    (map_eq_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ))).not.mpr
      hi.ne_zero
  exact ((Ideal.span_singleton_prime hn).mp hp).irreducible

#print axioms project_irred_Q
end Buchi.S2
