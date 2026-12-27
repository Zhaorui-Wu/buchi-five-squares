import Mathlib

open MvPolynomial

namespace Buchi.S2

variable {R : Type*} [CommRing R]

/-- The integer constants alone force characteristic zero at the generic point. -/
theorem specialize_charZero (a : Fin 5 → R) (v : Fin 5 → ℤ)
    (h : ∀ P : MvPolynomial (Fin 5) ℤ, aeval a P = 0 → eval v P = 0) :
    CharZero R := by
  constructor
  intro m n hmn
  have hz := h ((m : MvPolynomial (Fin 5) ℤ) - n) (by rw [map_sub, map_natCast,
    map_natCast, hmn, sub_self])
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hz
  exact Int.ofNat_inj.mp hz

/-- Clearing rational denominators gives an integral polynomial, with
a multiplier that remains invertible under any rational evaluation. -/
private theorem integral_multiple (P : MvPolynomial (Fin 5) ℚ) :
    ∃ (Q : MvPolynomial (Fin 5) ℤ) (U : MvPolynomial (Fin 5) ℚ),
      IsUnit U ∧ P * U = MvPolynomial.map (algebraMap ℤ ℚ) Q := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin 5) (R := ℤ) (S := ℚ)
  obtain ⟨⟨Q,d⟩,hd⟩ := IsLocalization.surj
    ((nonZeroDivisors ℤ).map (C (σ := Fin 5))) P
  exact ⟨Q, _, IsLocalization.map_units (MvPolynomial (Fin 5) ℚ) d, hd⟩

theorem specialize_rational (a : Fin 5 → R) (v : Fin 5 → ℤ)
    (h : ∀ P : MvPolynomial (Fin 5) ℤ, aeval a P = 0 → eval v P = 0)
    (E : Type*) [Field E] [CharZero E] (ι : R →+* E) (hi : Function.Injective ι)
    (P : MvPolynomial (Fin 5) ℚ) (hP : aeval (ι ∘ a) P = 0) :
    eval (fun i => (v i : ℚ)) P = 0 := by
  obtain ⟨Q,U,hU,he⟩ := integral_multiple P
  have hc : aeval (ι ∘ a) (MvPolynomial.map (algebraMap ℤ ℚ) Q) = ι (aeval a Q) := by
    clear he
    induction Q using MvPolynomial.induction_on with
    | C n => simp
    | add A B ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X A i ha => simp only [map_mul, map_X, aeval_X, ha, Function.comp_apply]
  have hQ : aeval a Q = 0 := by
    apply hi
    rw [← hc, ← he, map_mul, hP, zero_mul, map_zero]
  let w : Fin 5 → ℚ := fun i => v i
  have hv := MvPolynomial.map_eval (algebraMap ℤ ℚ) v Q
  rw [h Q hQ, map_zero, ← he, map_mul] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_right ((hU.map (eval w)).ne_zero)

#print axioms specialize_charZero
#print axioms specialize_rational

end Buchi.S2
