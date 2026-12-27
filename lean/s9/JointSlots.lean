import BridgeScale

open Polynomial
namespace Buchi.S9
noncomputable section
variable {ι S : Type} [CommRing S] (σ : S →+* S[X]) (w : ι → ℕ)

theorem slotScale_monomial (e : ι →₀ ℕ) (a : S) :
    slotScale σ w (MvPolynomial.monomial e a) =
      X ^ (Finsupp.weight w e) * ((σ a).map MvPolynomial.C * C (MvPolynomial.monomial e 1)) := by
  simp only [slotScale, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, coe_mapRingHom,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, ← Finset.prod_pow_eq_pow_sum,
    ← map_pow, ← map_prod, MvPolynomial.prod_X_pow_eq_monomial,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm (e _)]
  ac_rfl

theorem slotScale_coeff (g : MvPolynomial ι S) (e : ι →₀ ℕ) (j : ℕ) :
    ((slotScale σ w g).coeff j).coeff e =
      (X ^ (Finsupp.weight w e) * σ (g.coeff e)).coeff j := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hf, hg, mul_add]
  | monomial d a =>
    rw [slotScale_monomial, coeff_X_pow_mul', MvPolynomial.coeff_monomial]
    by_cases he : d = e
    · subst d
      rw [ite_eq_left rfl, coeff_X_pow_mul']
      split
      · simp [coeff_mul_C, coeff_map, MvPolynomial.coeff_C_mul]
      · simp
    · split <;> simp [he, coeff_mul_C, coeff_map, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial]

theorem slotScale_coeff_bound (g : MvPolynomial ι S) (e : ι →₀ ℕ) (d : ℕ)
    (h : (slotScale σ w g).natDegree ≤ d) :
    (σ (g.coeff e)).natDegree ≤ d - Finsupp.weight w e := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hz := coeff_eq_zero_of_natDegree_lt
    (show (slotScale σ w g).natDegree < j + Finsupp.weight w e by omega)
  have he := slotScale_coeff σ w g e (j + Finsupp.weight w e)
  rw [hz, coeff_X_pow_mul] at he
  simpa using he.symm

theorem slotScale_pure (f : MvPolynomial ι S) (d : ℕ)
    (hf : ∀ e ∈ f.support, Finsupp.weight w e ≤ d) :
    (slotScale C w f).natDegree ≤ d := by
  rw [f.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro e he
  rw [slotScale_monomial, map_C, ← map_mul]
  apply natDegree_mul_le.trans
  rw [natDegree_C, add_zero]
  exact (natDegree_X_pow_le _).trans (hf e he)

#print axioms slotScale_coeff_bound
#print axioms slotScale_pure
end
end Buchi.S9
