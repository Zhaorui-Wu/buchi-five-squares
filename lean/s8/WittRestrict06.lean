import WittMove06
import RestrictJet

open Polynomial Buchi.S9
namespace Arithmetic.WittCoordinateVanishing.Buchi06

theorem witt_restriction {K : Type} [Field K] (p P : ℕ) [Fact p.Prime] [CharP K p]
    (x : K) (d : Derivation (frobenius K p).fieldRange K K)
    (θ : K → K[X]) (h0 : ∀ c, (θ c).coeff 0 = c) (h1 : ∀ c, (θ c).coeff 1 = d c)
    (T : MvPolynomial Vert K → (MvPolynomial Vert K)[X])
    (ha : ∀ f g, X^P ∣ T (f+g) - (T f + T g))
    (hm : ∀ f g, X^P ∣ T (f*g) - T f * T g)
    (hc : ∀ a, X^P ∣ T (MvPolynomial.C a) - (θ a).map MvPolynomial.C)
    (hv : ∀ i, X^P ∣ T (MvPolynomial.X i) - moved p x i) :
    ∃ τ : K[X] → K[X][X],
      (∀ f, X^P ∣ T (toMvPolynomial (top 20) f) - (τ f).map (toMvPolynomial (top 20)).toRingHom) ∧
      ∀ f n, ((τ f).coeff 1).coeff n = d (f.coeff n) - x^(p-1) * f.derivative.coeff n := by
  let ι : K[X] →+* MvPolynomial Vert K := (toMvPolynomial (top 20)).toRingHom
  have eC : ι.comp C = MvPolynomial.C := by
    apply RingHom.ext; intro a; exact toMvPolynomial_C (top 20) a
  have eX : ι X = MvPolynomial.X (top 20) := toMvPolynomial_X _
  apply restrictGenerators d (x^(p-1)) P ι T ha hm
  · intro a
    refine ⟨(θ a).map C,?_, by rw [coeff_map, h0],by rw [coeff_map, h1]⟩
    rw [Polynomial.map_map,eC,show ι (C a) = MvPolynomial.C a from toMvPolynomial_C _ _]
    exact hc a
  · refine ⟨C X + (carry p x).map C,?_,?_,?_⟩
    · rw [eX,Polynomial.map_add,Polynomial.map_C,eX,Polynomial.map_map,eC]
      simpa only [moved_first] using hv (top 20)
    · simp [carry_zero]
    · simp [carry_one]

#print axioms witt_restriction
end Arithmetic.WittCoordinateVanishing.Buchi06
