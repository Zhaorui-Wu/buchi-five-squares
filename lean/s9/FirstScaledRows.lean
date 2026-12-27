import FirstMix
import Dehomogenize

open MvPolynomial
namespace Buchi.S9

/-- The coefficient and side weights add to the same total in each term.
    Moving the scaling off the coefficients therefore dilates the side
    variables by the inverse weights and leaves one common factor. -/
theorem first_scaled_rows {k L : Type} [Field k] [Field L] (p : ℕ) (t : L) (ht : t ≠ 0)
    (Q : MvPolynomial (Fin 21) (BoxSlots k 21))
    (hq : ∀ b ∈ Q.support, ∀ i ∈ (Q.coeff b).support,
      Finsupp.weight (hWeight p) i + Finsupp.weight (rawSide p) b = 44 * BuchiS8.A * p^21)
    (f g : BoxSlots k 21 →+* L) (hf : ∀ r, f (C r) = g (C r))
    (hx : ∀ i, f (X i) = t^(hWeight p i) * g (X i)) (u : Fin 21 → L) :
    eval₂Hom f u Q = t^(44 * BuchiS8.A * p^21) *
      eval₂Hom g (fun i => t⁻¹ ^ rawSide p i * u i) Q := by
  rw [Q.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨i, hi⟩ := support_nonempty.mpr (mem_support_iff.mp hb)
  have hh : IsWeightedHomogeneous (hWeight p) (Q.coeff b)
      (Finsupp.weight (hWeight p) i) :=
    fun j hj => Nat.add_right_cancel
      ((hq b hb j (mem_support_iff.mpr hj)).trans (hq b hb i hi).symm)
  have hu : b.prod (fun j e => (t⁻¹ ^ rawSide p j * u j)^e) =
      t⁻¹ ^ Finsupp.weight (rawSide p) b * b.prod (fun j e => u j ^ e) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
      ← Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
      Nat.mul_comm (b _)]
  rw [eval₂Hom_monomial, eval₂Hom_monomial, weightedDilation f g t hf hx hh,
    ← hq b hb i hi, pow_add, hu, inv_pow]
  field_simp

#print axioms first_scaled_rows
end Buchi.S9
