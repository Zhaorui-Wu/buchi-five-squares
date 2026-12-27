import InverseNormalize

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

variable {R : Type} [CommRing R] {w : Slot → ℕ} {f : MvPolynomial Slot R} {n : ℕ}

private theorem weight_coeff_ne (w : Slot → ℕ) {a : Index} (ha : a ∈ f.support) :
    (slotScale C w f).coeff (Finsupp.weight w a) ≠ 0 := by
  intro hz
  have he := slotScale_coeff C w f a (Finsupp.weight w a)
  rw [hz, coeff_mul_C, coeff_X_pow, ite_eq_left rfl, one_mul] at he
  exact MvPolynomial.mem_support_iff.mp ha (by simpa using he.symm)

/-- Divisibility after slot dilation bounds every individual exponent vector. -/
theorem min_slot_order (h : X^n ∣ slotScale C w f) {a : Index} (ha : a ∈ f.support) :
    n ≤ Finsupp.weight w a := by
  by_contra! hlt
  exact weight_coeff_ne w ha ((X_pow_dvd_iff.mp h) _ hlt)

/-- A pure dilation identity gives the exact weight of each monomial. -/
theorem exact_slot_order (h : slotScale C w f = X^n * C f) {a : Index} (ha : a ∈ f.support) :
    Finsupp.weight w a = n := by
  by_contra hne
  apply weight_coeff_ne w ha
  rw [h, coeff_mul_C, coeff_X_pow]
  simp [hne]

#print axioms min_slot_order
#print axioms exact_slot_order
end
end Buchi.S7
