import DescentJet
open Polynomial
namespace Buchi.S9

/-- A truncated map needs checking only on the field and a single Witt slot.
The restriction and its first differential are then forced on every polynomial. -/
theorem restrictGenerators {K R k : Type*} [Field K] [CommRing R] [Field k] [Algebra k K]
    (d : Derivation k K K) (b : K)
    (P : ℕ) (ι : K[X] →+* R) (T : R → R[X])
    (ha : ∀ f g, X^P ∣ T (f+g) - (T f + T g))
    (hm : ∀ f g, X^P ∣ T (f*g) - T f * T g)
    (hC : ∀ a, ∃ u : K[X][X], X^P ∣ T (ι (C a)) - u.map ι ∧
      u.coeff 0 = C a ∧ u.coeff 1 = C (d a))
    (hX : ∃ z : K[X][X], X^P ∣ T (ι X) - z.map ι ∧
      z.coeff 0 = X ∧ z.coeff 1 = -C b) :
    ∃ τ : K[X] → K[X][X], (∀ f, X^P ∣ T (ι f) - (τ f).map ι) ∧
      ∀ f n, ((τ f).coeff 1).coeff n = d (f.coeff n) - b * f.derivative.coeff n := by
  obtain ⟨z,hz,hz0,hz1⟩ := hX
  have aux (f : K[X]) : ∃ u : K[X][X], X^P ∣ T (ι f) - u.map ι ∧ u.coeff 0 = f ∧
      ∀ n, (u.coeff 1).coeff n = d (f.coeff n) - b * f.derivative.coeff n := by
    induction f using Polynomial.induction_on with
    | C a =>
      obtain ⟨u,hu,hu0,hu1⟩ := hC a
      refine ⟨u,hu,hu0,?_⟩
      intro n
      rw [hu1, derivative_C]
      cases n <;> simp
    | add f g hf hg =>
      obtain ⟨u,hu,hu0,hu1⟩ := hf
      obtain ⟨w,hw,hw0,hw1⟩ := hg
      refine ⟨u+w,?_,by rw [coeff_add,hu0,hw0],?_⟩
      · rw [map_add, Polynomial.map_add]
        convert dvd_add (ha (ι f) (ι g)) (dvd_add hu hw) using 1
        ring
      · intro n
        rw [coeff_add, coeff_add, hu1, hw1, coeff_add, map_add,
          map_add, coeff_add]
        ring
    | monomial n a h =>
      obtain ⟨u,hu,hu0,hu1⟩ := h
      rw [pow_succ, ← mul_assoc]
      generalize hf : C a * X^n = f at *
      refine ⟨u*z,?_,by rw [mul_coeff_zero,hu0,hz0],?_⟩
      · rw [map_mul, Polynomial.map_mul]
        have h' := dvd_add (dvd_mul_of_dvd_right hz (T (ι f)))
          (dvd_mul_of_dvd_left hu (z.map ι))
        rw [mul_sub, sub_mul, sub_add_sub_cancel] at h'
        simpa only [sub_add_sub_cancel] using dvd_add (hm (ι f) (ι X)) h'
      · intro i
        rw [mul_coeff_one,hz0,hz1,hu0,derivative_mul,derivative_X,mul_one,
          mul_neg,coeff_add,coeff_neg,coeff_mul_C,coeff_add]
        cases i with
        | zero => simp; ring
        | succ i => rw [coeff_mul_X,coeff_mul_X,coeff_mul_X,hu1]; ring
  choose τ h using aux
  exact ⟨τ,fun f => (h f).1,fun f => (h f).2.2⟩

#print axioms restrictGenerators
end Buchi.S9
