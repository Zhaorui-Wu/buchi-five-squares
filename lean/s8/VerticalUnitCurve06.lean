import VerticalUnitField06
import CurveSimple
open Polynomial Buchi.S9
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- The vertical elimination on a simple-root chart of the curve.
No perfectness assumption on the function field or multiplicity assumption on g. -/
theorem vertical_unit_curve {K : Type} [Field K]
    (k : Type) [Field k] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (hp : BuchiS8.R ^ 22 < p) (x : K)
    (ht : Transcendental k x) (v : K)
    (f : (IntermediateField.adjoin k ({x^(p^21)} : Set K))[X])
    (hf : aeval v f = 0) (hd : aeval v f.derivative ≠ 0)
    (hg : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set K))
      ({v} : Set K) = ⊤) :
    ∃ T : MvPolynomial Vert K → (MvPolynomial Vert K)[X],
      (∀ f, (T f).coeff 0 = f) ∧
      (∀ f g, X^(p^21) ∣ T (f+g) - (T f + T g)) ∧
      (∀ f g, X^(p^21) ∣ T (f*g) - T f * T g) ∧
      (X^(p^21) ∣ T (MvPolynomial.C x) - (C (MvPolynomial.C x) + X)) ∧
      (X^(p^21) ∣ T (MvPolynomial.C v) - C (MvPolynomial.C v)) ∧
      (∀ i, X^(p^21) ∣ T (MvPolynomial.X i) - moved p x i) ∧
      ∀ Q : MvPolynomial Vert K, Q ≠ 0 →
        Q ∈ submoduleDep p _ K 1 ((100 * BuchiS8.R : ℕ):ℝ) →
        Ideal.span {z | ∃ I, asIdealEqP p 1 I ≤ 41 ∧
          ∃ j < p^21, z = (T (D p K I Q)).coeff j} = ⊤ := by
  haveI := curve_simple k (p^21) x v f hf hd hg
  obtain ⟨z,hz⟩ := coefficient_fixed_power k p 21 x v (separable_of_simple_root v f hf hd)
  obtain ⟨T,h0,ha,hm,hx,hfix,hv,hu⟩ := vertical_unit_field k p hp x ht
  exact ⟨T,h0,ha,hm,hx,by simpa only [hz] using hfix z,hv,hu⟩

#print axioms vertical_unit_curve
end Arithmetic.WittCoordinateVanishing.Buchi06
