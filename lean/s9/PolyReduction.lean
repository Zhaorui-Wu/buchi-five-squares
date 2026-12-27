import MonicReduction
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Basic

namespace Buchi.S9

open MvPolynomial

variable {K R σ τ : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Scaling every generator by the indeterminate separates the degrees. -/
theorem coeff_scaled_aeval (u : τ → R) (F : MvPolynomial τ K) (d : ℕ) :
    (aeval (fun i => Polynomial.C (u i) * Polynomial.X) F).coeff d =
      aeval u (homogeneousComponent d F) := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG => simp [hF, hG]
  | monomial m c =>
      rw [aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod]
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
        homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
      rw [Finsupp.degree_apply]
      split_ifs <;> simp [aeval_monomial, Finsupp.prod]

variable [Fintype σ]

/-- More than card σ + 1 generators yield a genuine positive-degree
    homogeneous relation. They need not themselves be homogeneous. -/
theorem exists_homogeneous_relation (V : Finset (MvPolynomial σ K))
    (hcard : Fintype.card σ + 1 < V.card) :
    ∃ d : ℕ, ∃ F : MvPolynomial V K, F.IsHomogeneous (d+1) ∧ F ≠ 0 ∧
      aeval (fun i : V => (i : MvPolynomial σ K)) F = 0 := by
  let u := fun i : V => (i : MvPolynomial σ K)
  let t := fun i => Polynomial.C (u i) * Polynomial.X
  have hdep : ¬ AlgebraicIndependent K t := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [← (MvPolynomial.optionEquivLeft K σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at hc
    simp [Cardinal.mk_fintype] at hc
    exact hcard.not_ge (by exact_mod_cast hc)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨G, hG, hne⟩ := hdep
  have hz (d : ℕ) : aeval u (homogeneousComponent d G) = 0 := by
    rw [← coeff_scaled_aeval]
    change (aeval t G).coeff d = 0
    rw [hG, Polynomial.coeff_zero]
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G ≠ 0 := by
    by_contra! h
    apply hne
    simpa [h] using (sum_homogeneousComponent G).symm
  cases d with
  | zero =>
      have hz0 := hz 0
      rw [homogeneousComponent_zero, aeval_C] at hz0
      have h0 := (algebraMap K (MvPolynomial σ K)).injective
        (hz0.trans (map_zero _).symm)
      exact (hd (by simp [h0])).elim
  | succ d =>
      exact ⟨d, _, homogeneousComponent_isHomogeneous _ _, hd, hz _⟩

variable [Infinite K] {I : Ideal (MvPolynomial σ K)}

theorem polynomial_reduction (I : Ideal (MvPolynomial σ K)) :
    ∃ (T : Finset (MvPolynomial σ K)) (b : ℕ),
      (∀ y ∈ T, y ∈ I) ∧ T.card ≤ Fintype.card σ + 1 ∧
      ∀ j : ℕ, I ^ (b+j) ≤ (Ideal.span (T : Set (MvPolynomial σ K))) ^ j := by
  obtain ⟨V, hV⟩ := IsNoetherian.noetherian I
  change Ideal.span (V : Set (MvPolynomial σ K)) = I at hV
  rw [← hV]
  exact reduction_of_relations _ exists_homogeneous_relation V

/-- All sufficiently large Frobenius powers work. No normalization
    hypothesis or degree bound on the normalization generators is needed. -/
theorem exists_pow_mem_map_poly {Q C : MvPolynomial σ K} {ρ p : ℕ}
    [ExpChar (MvPolynomial σ K) p] (hQ : Q ∈ I ^ ρ ⊔ Ideal.span {C}) (hρ : 0 < ρ) :
    ∃ b : ℕ, ∀ a : ℕ, b + ρ ≤ p ^ a → ∃ M : ℕ,
      ρ * M ≤ (Fintype.card σ + 2) * p ^ a ∧ Q ^ M * C ^ (p ^ a - 1) ∈
      Ideal.map (iterateFrobenius (MvPolynomial σ K) p a) (I ⊔ Ideal.span {C}) := by
  obtain ⟨T, b, hT, hcard, hred⟩ := polynomial_reduction I
  exact ⟨b, fun a hq => exists_pow_mem_map a hQ hT hcard hred hρ (Nat.succ_pos _) hq⟩

#print axioms exists_pow_mem_map_poly

end Buchi.S9
