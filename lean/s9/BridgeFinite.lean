import BridgeScale
import BridgeCurve
import FiniteVertical06

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev Base9 (k : Type) [Field k] := MvPolynomial Vert k[X]
abbrev grade9 (k : Type) [Field k] (p : ℕ) := slotScale (xScale k) (slotWeight p)
abbrev raw9 (k : Type) [Field k] (p : ℕ) := rawScale (grade9 k p) 21 p
abbrev star9 (P : ℕ) (c : k[X][X]) : (Base9 k)[X] :=
  (curveStar P c).map MvPolynomial.C

/-- Retain the concrete shift and finite list produced for a fixed Q.
    This is the output needed by the subsequent determinant, not an input. -/
def FiniteJets (p : ℕ) [Fact p.Prime] (x v : K) (Q : MvPolynomial Vert K) : Prop :=
  ∃ T : MvPolynomial Vert K → (MvPolynomial Vert K)[X],
    (∀ f, (T f).coeff 0 = f) ∧
    (∀ f g, X^(p^21) ∣ T (f+g) - (T f + T g)) ∧
    (∀ f g, X^(p^21) ∣ T (f*g) - T f * T g) ∧
    (X^(p^21) ∣ T (MvPolynomial.C x) - (C (MvPolynomial.C x) + X)) ∧
    (X^(p^21) ∣ T (MvPolynomial.C v) - C (MvPolynomial.C v)) ∧
    (∀ i, X^(p^21) ∣ T (MvPolynomial.X i) - moved p x i) ∧
    ∃ U : Finset (MvPolynomial Vert K), Ideal.span (↑U : Set (MvPolynomial Vert K)) = ⊤ ∧
      ∀ z ∈ U, ∃ I, Finsupp.weight (slotWeight p) I ≤ 41 * p^21 ∧
        ∃ j < p^21, z = (T (D p K I Q)).coeff j

/-- From the actual (9.3) coefficient to the vertical finite list.
    Generic-point data consist of the evaluation kernel and generation;
    transcendence and the simple-root chart are derived. -/
theorem finite_of_lift (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (hp : BuchiS8.R ^ 22 < p) (x v : K) (c : k[X][X])
    (hker : ∀ f : k[X][X], eval₂RingHom (aeval x).toRingHom v f = 0 ↔ curveStar (p^21) c ∣ f)
    (hg : IntermediateField.adjoin (IntermediateField.adjoin k ({x} : Set K))
      ({v} : Set K) = ⊤)
    (F G : (Base9 k)[X]) (hy : F.derivative ≠ 0)
    (hc : expand _ (p^21) (star9 (p^21) c) = F^(p^21))
    (hn : ¬ star9 (p^21) c ∣ G)
    (hb : (raw9 k p (MvPolynomial.C (expand _ (p^21) G))).natDegree ≤
      100 * BuchiS8.R * p^21) :
    let Q := curveValue (aeval (R := k) x).toRingHom v G
    Q ≠ 0 ∧ ExpCardCondition (slotWeight p) Q (100 * BuchiS8.R * p^21) ∧
      FiniteJets p x v Q := by
  have hder := curveStar_derivative p 21 F (curveStar (p^21) c) hy hc
  obtain ⟨ht,f,hf,hd⟩ := curve_chart (p^21) x v c hder hker
  have hz := coefficient_fixed_power k p 21 x v (separable_of_simple_root v f hf hd)
  have hne := curveValue_ne_zero _ _ _ hker G hn
  have hw := specialized_weight (xScale k) (slotWeight p) (xScale_one k)
    (aeval (R := k) x).toRingHom v 21 p (p^21) _ hz G hb
  obtain ⟨T,h0,ha,hm,hx,hv,hY,hU⟩ := vertical_finite k p hp x ht v f hf hd hg
  exact ⟨hne, hw, T,h0,ha,hm,hx,hv,hY,hU _ hne hw⟩

#print axioms finite_of_lift
end
end Buchi.S9
