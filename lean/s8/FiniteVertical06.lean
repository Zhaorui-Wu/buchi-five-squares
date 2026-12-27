import VerticalUnitCurve06
open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Arithmetic.WittCoordinateVanishing.Buchi06

def slotWeight (p : ℕ) (i : Vert) : ℕ := p^(i.1.2+1)

theorem original_units (p : ℕ) [Fact p.Prime] (a : Vert →₀ ℕ) (b : ℕ) :
    asIdealEqP p 1 a ≤ (b:ℝ) ↔ Finsupp.weight (slotWeight p) a ≤ b*p^21 := by
  have hp := (Fact.out : p.Prime).pos
  have he : Finsupp.weight (slotWeight p) a =
      Finsupp.weight (fun i : Vert => p^i.1.2) a * p := by
    simp only [Finsupp.weight_apply,Finsupp.sum,slotWeight,pow_succ,Finset.sum_mul,
      smul_eq_mul,mul_assoc]
  rw [he,pow_succ,← mul_assoc,Nat.mul_le_mul_right_iff hp]
  rw [← mul_le_mul_iff_left₀ (show (0:ℝ) < (p:ℝ)^20 by positivity),vertWeight]
  norm_cast

/-- A finite list for the determinant argument in the paper's original
    weights p,...,p²¹, not the renormalized elimination weights. -/
theorem vertical_finite {K : Type} [Field K]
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
        ExpCardCondition (slotWeight p) Q (100 * BuchiS8.R * p^21) →
        ∃ U : Finset (MvPolynomial Vert K), Ideal.span (↑U : Set (MvPolynomial Vert K)) = ⊤ ∧
          ∀ z ∈ U, ∃ I, Finsupp.weight (slotWeight p) I ≤ 41 * p^21 ∧
            ∃ j < p^21, z = (T (D p K I Q)).coeff j := by
  obtain ⟨T,h0,ha,hm,hx,hv,hY,hU⟩ := vertical_unit_curve k p hp x ht v f hf hd hg
  refine ⟨T,h0,ha,hm,hx,hv,hY,?_⟩
  intro Q hn hq
  have hs : Q ∈ submoduleDep p _ K 1 ((100 * BuchiS8.R : ℕ):ℝ) := by
    rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff]
    exact fun a ha => (original_units p a _).mpr (hq a ha)
  obtain ⟨U, hu, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).mp (hU Q hn hs))
  refine ⟨U, (Ideal.eq_top_iff_one _).mpr h1, ?_⟩
  intro z hz
  obtain ⟨I,hI,hj⟩ := hu hz
  exact ⟨I,(original_units p I 41).mp (by simpa using hI),hj⟩

#print axioms vertical_finite
end Arithmetic.WittCoordinateVanishing.Buchi06
