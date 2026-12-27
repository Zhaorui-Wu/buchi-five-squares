import Mathlib

open MvPolynomial
namespace Buchi.S9

variable {σ L E : Type*} [Field L] [Field E] [Algebra L E]

/-- Apply an L-linear functional to every coefficient, keeping the monomials. -/
noncomputable def projectCoeffs (ℓ : E →ₗ[L] L) (F : MvPolynomial σ E) : MvPolynomial σ L :=
  .ofCoeff (Finsupp.mapRange ℓ (map_zero ℓ) (AddMonoidAlgebra.coeff F))

theorem coeff_projectCoeffs (ℓ : E →ₗ[L] L) (F : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (projectCoeffs ℓ F).coeff m = ℓ (F.coeff m) := rfl

/-- Although ℓ need not respect products in E, it respects a product
    in which one polynomial is defined over the base field. -/
theorem projectCoeffs_mul (ℓ : E →ₗ[L] L) (f : MvPolynomial σ L) (A : MvPolynomial σ E) :
    projectCoeffs ℓ (MvPolynomial.map (algebraMap L E) f * A) = f * projectCoeffs ℓ A := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_projectCoeffs, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, coeff_projectCoeffs, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Descend the full representation in a generated ideal, without
    choosing a finite subextension or assuming E/L is algebraic. -/
theorem projectCoeffs_mem (ℓ : E →ₗ[L] L) (s : Set (MvPolynomial σ L))
    (F : MvPolynomial σ E)
    (hi : F ∈ Ideal.span (MvPolynomial.map (algebraMap L E) '' s)) :
    projectCoeffs ℓ F ∈ Ideal.span s := by
  suffices ∀ A : MvPolynomial σ E, projectCoeffs ℓ (F * A) ∈ Ideal.span s by
    simpa using this 1
  induction hi using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    intro A
    rw [projectCoeffs_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
  | zero =>
    intro A
    rw [zero_mul, show projectCoeffs ℓ (0 : MvPolynomial σ E) = 0 by
      apply MvPolynomial.ext
      intro m
      simp [coeff_projectCoeffs]]
    exact zero_mem _
  | add f g _ _ ihf ihg =>
    intro A
    rw [add_mul, show projectCoeffs ℓ (f*A + g*A) =
      projectCoeffs ℓ (f*A) + projectCoeffs ℓ (g*A) by
        apply MvPolynomial.ext
        intro m
        simp [coeff_projectCoeffs]]
    exact add_mem (ihf A) (ihg A)
  | smul c f _ ih =>
    intro A
    rw [smul_eq_mul, mul_comm c f, mul_assoc]
    exact ih _

/-- Preserve any selected nonzero coefficient (normalizing it to one).
    The support can shrink but never acquires a new monomial. -/
theorem descend_support (s : Set (MvPolynomial σ L))
    (F : MvPolynomial σ E)
    (hi : F ∈ Ideal.span (MvPolynomial.map (algebraMap L E) '' s))
    (m : σ →₀ ℕ) (hm : m ∈ F.support) :
    ∃ G ∈ Ideal.span s, G.coeff m = 1 ∧ G.support ⊆ F.support := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one L (mem_support_iff.mp hm)
  refine ⟨projectCoeffs ℓ F, projectCoeffs_mem ℓ s F hi, hℓ, ?_⟩
  intro d hd
  rw [mem_support_iff, coeff_projectCoeffs] at hd
  exact mem_support_iff.mpr (fun hz => hd (by rw [hz, map_zero]))

/-- §9.3: if the extended ideal contains a nonzero polynomial in one
    variable, the original ideal contains a monic one of the very same
    degree. In particular the strict cutoff P is preserved. -/
theorem descend_univariate (s : Set (MvPolynomial σ L)) (v : σ)
    (F : MvPolynomial σ E) (hn : F ≠ 0) (hv : F.vars ⊆ {v})
    (hi : F ∈ Ideal.span (MvPolynomial.map (algebraMap L E) '' s)) :
    ∃ g : Polynomial L, g.Monic ∧ g.natDegree = F.degreeOf v ∧
      Polynomial.aeval (X v : MvPolynomial σ L) g ∈ Ideal.span s := by
  classical
  have single : ∀ d ∈ F.support, d = Finsupp.single v (d v) :=
    fun d hd => Finsupp.support_subset_singleton.mp
      ((support_subset_vars_of_mem_support hd).trans hv)
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.mpr hn)
    (fun d => d v)
  have hdeg : F.degreeOf v = m v := by rw [degreeOf_eq_sup]; exact he
  obtain ⟨G,hG,hc,hs⟩ := descend_support s F hi m hm
  have hmem : m ∈ G.support := mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
  let g := ∑ d ∈ G.support, Polynomial.C (G.coeff d) * Polynomial.X ^ (d v)
  have hle : g.natDegree ≤ m v := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      ((monomial_le_degreeOf v (hs hd)).trans_eq hdeg)
  have htop : g.coeff (m v) = 1 := by
    rw [show g = _ from rfl, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single_of_mem m hmem]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, hc]
    · intro d hd hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro heq
      apply hne
      exact (single d (hs hd)).trans (by rw [← heq, ← single m hm])
  refine ⟨g, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle htop,
    (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact one_ne_zero)).trans
      hdeg.symm, ?_⟩
  suffices Polynomial.aeval (X v : MvPolynomial σ L) g = G by rwa [this]
  unfold g
  rw [map_sum]
  refine Eq.trans ?_ (MvPolynomial.as_sum G).symm
  apply Finset.sum_congr rfl
  intro d hd
  rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
    C_mul_X_pow_eq_monomial, ← single d (hs hd)]

#print axioms descend_univariate
end Buchi.S9
