import InverseOrder

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section

/-- Dilation acts on the inner variables only. Divisibility therefore
controls every monomial of each individual increment coefficient. -/
theorem nested_order {R : Type} [CommRing R] {ι : Type} {w : ι → ℕ}
    {f : MvPolynomial Slot (MvPolynomial ι R)} {n : ℕ}
    (h : X^n ∣ slotScale (slotScale C w) (fun _ : Slot => 0) f)
    (i : Index) (a : ι →₀ ℕ) (ha : a ∈ (f.coeff i).support) :
    n ≤ Finsupp.weight w a := by
  by_contra! hlt
  have hz := (X_pow_dvd_iff.mp h) _ hlt
  have ho := slotScale_coeff (slotScale C w) (fun _ : Slot => 0) f i (Finsupp.weight w a)
  have hw : Finsupp.weight (fun _ : Slot => (0 : ℕ)) i = 0 := by
    simp [Finsupp.weight_apply]
  rw [hz, hw, pow_zero, one_mul] at ho
  have hi := slotScale_coeff C w (f.coeff i) a (Finsupp.weight w a)
  rw [← ho, coeff_mul_C, coeff_X_pow, ite_eq_left rfl, one_mul] at hi
  exact MvPolynomial.mem_support_iff.mp ha (by simpa using hi.symm)

#print axioms nested_order
end
end Buchi.S7
