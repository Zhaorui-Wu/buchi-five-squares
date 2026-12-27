import VerticalOverField06
import DescentJet
open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- All 20 eliminations, descent, and the jet argument, with no
    assumption on the existence, factorization or degree of g. -/
theorem vertical_unit_of_translation {K : Type} [Field K]
    (K₀ : Type*) [Field K₀] [Algebra K₀ K]
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] [PerfectRing K₀ p] [CharP K p]
    (x : K) [Algebra.IsSeparable (IntermediateField.adjoin K₀ ({x} : Set K)) K]
    (d : Derivation (frobenius K p).fieldRange K K) (hx : d x = 1)
    (T : MvPolynomial Vert K → (MvPolynomial Vert K)[X])
    (h0 : ∀ f, (T f).coeff 0 = f)
    (ha : ∀ f g, X^(p^21) ∣ T (f+g) - (T f + T g))
    (hm : ∀ f g, X^(p^21) ∣ T (f*g) - T f * T g)
    (τ : K[X] → K[X][X])
    (hc : ∀ f, X^(p^21) ∣ T (toMvPolynomial (top 20) f) - (τ f).map (toMvPolynomial (top 20)).toRingHom)
    (h1 : ∀ f n, ((τ f).coeff 1).coeff n =
        d (f.coeff n) - x^(p-1) * f.derivative.coeff n)
    (hp : BuchiS8.R ^ 22 < p) (Q : MvPolynomial Vert K) (hn : Q ≠ 0)
    (hq : Q ∈ submoduleDep p _ K 1 ((100 * BuchiS8.R : ℕ):ℝ)) :
    Ideal.span {z | ∃ I, asIdealEqP p 1 I ≤ 41 ∧
      ∃ j < p^21, z = (T (D p K I Q)).coeff j} = ⊤ := by
  obtain ⟨g,hg,hd,hi⟩ := vertical_over_field p hp K Q hn hq
  apply Buchi.S9.vertical_unit_from_generators K₀ p (p^21) x d hx (top 20)
    T h0 ha hm τ hc h1 _ _ _ g hg hd hi
  rintro f ⟨I,hI,rfl⟩ j hj
  exact Ideal.subset_span ⟨I,hI,j,hj,rfl⟩

#print axioms vertical_unit_of_translation
end Arithmetic.WittCoordinateVanishing.Buchi06
