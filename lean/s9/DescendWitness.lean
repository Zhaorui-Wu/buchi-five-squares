import ContractBox
import Descent

/-! Descent of a §9 witness along any field extension. In particular the
    independent matrix entries need not be specialized in the base field. -/

open MvPolynomial
namespace Buchi.S9

variable {k K σ J : Type*} [Field k] [Field K]
    {H : MvPolynomial σ k} {U : J → MvPolynomial σ k}
    {w : σ → ℕ} {S : Set σ} {u : J → ℕ} {c n : ℕ}

section Algebra
variable [Algebra k K]

/-- Only finitely many basis coordinates of the coefficients of G occur.
    If every coordinate polynomial were a multiple of H, so would G be. -/
theorem exists_projection_not_dvd {G : MvPolynomial σ K}
    (hn : ¬ MvPolynomial.map (algebraMap k K) H ∣ G) :
    ∃ f : K →ₗ[k] k, ¬ H ∣ projectCoeffs f G := by
  classical
  let B := Module.Free.chooseBasis k K
  let T := G.support.biUnion fun d => (B.repr (G.coeff d)).support
  have hsum : (∑ i ∈ T, C (B i) *
      MvPolynomial.map (algebraMap k K) (projectCoeffs (B.coord i) G)) = G := by
    apply MvPolynomial.ext
    intro d
    have hs : B.repr (G.coeff d) ∈ Finsupp.supported k k (T : Set _) := by
      intro i hi
      have hd : G.coeff d ≠ 0 := by
        intro hz
        simp [hz] at hi
      exact Finset.mem_biUnion.mpr ⟨d, mem_support_iff.mpr hd, hi⟩
    rw [coeff_sum]
    refine Eq.trans ?_ (B.linearCombination_repr (G.coeff d))
    rw [Finsupp.linearCombination_apply_of_mem_supported k hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, coeff_map, coeff_projectCoeffs, Module.Basis.coord_apply,
      Algebra.smul_def, mul_comm]
  by_contra! h
  apply hn
  rw [← hsum]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
    (map_dvd (MvPolynomial.map (algebraMap k K)) (h (B.coord i))) _

private theorem project_weight (f : K →ₗ[k] k) {G : MvPolynomial σ K}
    (h : IsWeightedHomogeneous w G n) :
    IsWeightedHomogeneous w (projectCoeffs f G) n := by
  intro d hd
  exact h (d := d) (fun hz => hd (by rw [coeff_projectCoeffs, hz, map_zero]))

private theorem project_ne_zero (f : K →ₗ[k] k) {G : MvPolynomial σ K}
    (h : projectCoeffs f G ≠ 0) : G ≠ 0 := by
  rintro rfl
  apply h
  ext d
  simp [coeff_projectCoeffs]

/-- Project the same coordinate in the equation and all its multipliers.
    The finite sum, the weight and the support bound are preserved. -/
theorem descend_witness
    (h : Witness w S (MvPolynomial.map (algebraMap k K) H) c
      (fun j => MvPolynomial.map (algebraMap k K) (U j)) u n) :
    Witness w S H c U u n := by
  classical
  obtain ⟨G,T,A,B,hn,hs,hg,he,ha,hb,hc⟩ := h
  obtain ⟨f,hf⟩ := exists_projection_not_dvd hn
  refine ⟨projectCoeffs f G, T, fun i => projectCoeffs f (A i), projectCoeffs f B,
    hf, ?_, project_weight f hg, ?_, fun i =>
    ⟨project_weight f (ha i).1, fun hi => (ha i).2 (project_ne_zero f hi)⟩,
    project_weight f hb, fun hi => hc (project_ne_zero f hi)⟩
  · apply mem_supported.mpr
    intro i hi
    obtain ⟨d,hd,hi⟩ := (mem_vars_iff_mem_support i).mp hi
    have hd' : d ∈ G.support := mem_support_iff.mpr
      (fun hz => mem_support_iff.mp hd (by rw [coeff_projectCoeffs, hz, map_zero]))
    exact mem_supported.mp hs ((mem_vars_iff_mem_support i).mpr ⟨d,hd',hi⟩)
  · have mul (a : MvPolynomial σ K) (b : MvPolynomial σ k) :
        projectCoeffs f (a * MvPolynomial.map (algebraMap k K) b) =
          projectCoeffs f a * b := by
      rw [mul_comm a, projectCoeffs_mul, mul_comm]
    rw [he, ← mul]
    simp_rw [← mul]
    apply MvPolynomial.ext
    intro d
    simp [coeff_projectCoeffs]

end Algebra

theorem descend_witness_of_embedding (f : k →+* K)
    (h : Witness w S (MvPolynomial.map f H) c (fun j => MvPolynomial.map f (U j)) u n) :
    Witness w S H c U u n := by
  let := f.toAlgebra
  exact descend_witness (K := K) h

#print axioms descend_witness_of_embedding

end Buchi.S9
