import Mathlib

open Polynomial
namespace Buchi.S9

/-- A transcendental scale separates the weighted pieces even after extending
    the coefficients of the vertical polynomials. -/
theorem scaled_independent {E D : Type} [Field E] [Field D] [Algebra E D]
    (t : D) (htt : Transcendental E t) (s : Finset ℕ)
    (f : ℕ → MvPolynomial (Fin 21) E)
    (h : ∑ a ∈ s, MvPolynomial.C (t^a) * MvPolynomial.map (algebraMap E D) (f a) = 0) :
    ∀ i ∈ s, f i = 0 := by
  intro i hi
  apply MvPolynomial.ext
  intro m
  have hm := congrArg (fun u : MvPolynomial (Fin 21) D => u.coeff m) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
  have hz : ∑ a ∈ s, C ((f a).coeff m) * X^a = 0 := by
    apply (transcendental_iff.mp htt)
    simpa only [map_sum, map_mul, map_pow, aeval_C, aeval_X, mul_comm] using hm
  have hc := congrArg (fun g : E[X] => g.coeff i) hz
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, hi] using hc

#print axioms scaled_independent
end Buchi.S9
