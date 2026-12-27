import Unit06
import CoefficientShift
import WittRestrict06
import ExtendShift

open Polynomial Buchi.S9
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

/-- §9.3. Construct the shift once for the whole field, before choosing Q.
All coordinates are those of actual Witt addition. Every P-th power is fixed. -/
theorem vertical_unit_field {K : Type} [Field K]
    (k : Type) [Field k] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (hp : BuchiS8.R ^ 22 < p) (x : K)
    [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set K)) K]
    (ht : Transcendental k x) :
    ∃ T : MvPolynomial Vert K → (MvPolynomial Vert K)[X],
      (∀ f, (T f).coeff 0 = f) ∧
      (∀ f g, X^(p^21) ∣ T (f+g) - (T f + T g)) ∧
      (∀ f g, X^(p^21) ∣ T (f*g) - T f * T g) ∧
      (X^(p^21) ∣ T (MvPolynomial.C x) - (C (MvPolynomial.C x) + X)) ∧
      (∀ a : K, X^(p^21) ∣ T (MvPolynomial.C (a^(p^21))) - C (MvPolynomial.C (a^(p^21)))) ∧
      (∀ i, X^(p^21) ∣ T (MvPolynomial.X i) - moved p x i) ∧
      ∀ Q : MvPolynomial Vert K, Q ≠ 0 →
        Q ∈ submoduleDep p _ K 1 ((100 * BuchiS8.R : ℕ):ℝ) →
        Ideal.span {z | ∃ I, asIdealEqP p 1 I ≤ 41 ∧
          ∃ j < p^21, z = (T (D p K I Q)).coeff j} = ⊤ := by
  obtain ⟨θ,d,h0,h1,hd,hx,ha,hm,hfix,ho,hz⟩ := coefficient_shift k p 21 x ht (by decide)
  obtain ⟨T,ht0,hta,htm,htc,htv⟩ := extendShift (p^21) (pow_pos (Fact.out : p.Prime).pos _)
    θ h0 ha hm ho hz (moved p x) (moved_zero p x)
  have lift (a : K) (f : K[X]) (he : X^(p^21) ∣ θ a - f) :
      X^(p^21) ∣ T (MvPolynomial.C a) - f.map MvPolynomial.C := by
    have h : X^(p^21) ∣ (θ a).map (MvPolynomial.C : K →+* MvPolynomial Vert K) - f.map MvPolynomial.C := by
      rw [← Polynomial.map_sub]
      simpa using map_dvd (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial Vert K)) he
    simpa only [sub_add_sub_cancel] using dvd_add (htc a) h
  refine ⟨T,ht0,hta,htm,?_,?_,htv,?_⟩
  · simpa using lift x _ hx
  · intro a
    simpa using lift _ _ (hfix a)
  intro Q hn hq
  obtain ⟨τ,hc,hder⟩ := witt_restriction p (p^21) x d θ h0 h1 T hta htm htc htv
  exact vertical_unit_of_translation k p x d hd T ht0 hta htm τ hc hder hp Q hn hq

#print axioms vertical_unit_field
end Arithmetic.WittCoordinateVanishing.Buchi06
