import Descent

/-! §9. Preserve the kernel of a polynomial chart when adjoining coefficients
that stay linearly independent over the chart field. -/
open MvPolynomial
namespace Buchi.S9
variable {k K D L σ τ : Type} [Field k] [Field K] [Field D] [Field L]
    [Algebra k K] [Algebra k D] [Algebra D L] [Algebra k L] [IsScalarTower k D L]

/-- The extended chart agrees with the chart over k on each original input. -/
theorem extend_chart_map (φ : MvPolynomial σ k →+* MvPolynomial τ D)
    (hc : ∀ b, φ (C b) = C (algebraMap k D b)) (ι : K →ₐ[k] L)
    (g : MvPolynomial σ k) :
    eval₂Hom (C.comp ι.toRingHom) (fun i => MvPolynomial.map (algebraMap D L) (φ (X i)))
      (MvPolynomial.map (algebraMap k K) g) = MvPolynomial.map (algebraMap D L) (φ g) := by
  suffices (eval₂Hom (C.comp ι.toRingHom)
      (fun i => MvPolynomial.map (algebraMap D L) (φ (X i)))).comp
      (MvPolynomial.map (algebraMap k K)) =
      (MvPolynomial.map (algebraMap D L)).comp φ from DFunLike.congr_fun this g
  apply MvPolynomial.ringHom_ext
  · intro b
    simp [hc, ← IsScalarTower.algebraMap_apply k D L]
  · intro i
    simp

/-- With no finiteness hypothesis on the extension, the chart kernel stays
principal. Only the finitely many basis coordinates occurring in f are used. -/
theorem extend_kernel (φ : MvPolynomial σ k →+* MvPolynomial τ D)
    (H : MvPolynomial σ k) (hker : ∀ f, φ f = 0 ↔ H ∣ f)
    (hc : ∀ b, φ (C b) = C (algebraMap k D b)) (ι : K →ₐ[k] L)
    (hlin : ∀ {I : Type} (b : I → K), LinearIndependent k b →
      LinearIndependent D (fun i => ι (b i))) (f : MvPolynomial σ K) :
    eval₂Hom (C.comp ι.toRingHom) (fun i => MvPolynomial.map (algebraMap D L) (φ (X i)))
      f = 0 ↔ MvPolynomial.map (algebraMap k K) H ∣ f := by
  classical
  constructor
  · intro hf
    let B := Module.Free.chooseBasis k K
    let T := f.support.biUnion fun m => (B.repr (f.coeff m)).support
    let G := fun i => projectCoeffs (B.coord i) f
    have hsum : (∑ i ∈ T, C (B i) * MvPolynomial.map (algebraMap k K) (G i)) = f := by
      apply MvPolynomial.ext
      intro m
      have hs : B.repr (f.coeff m) ∈ Finsupp.supported k k (T : Set _) := by
        intro i hi
        have hm : f.coeff m ≠ 0 := by
          intro hz
          simp [hz] at hi
        exact Finset.mem_biUnion.mpr ⟨m, mem_support_iff.mpr hm, hi⟩
      rw [coeff_sum]
      refine Eq.trans ?_ (B.linearCombination_repr (f.coeff m))
      rw [Finsupp.linearCombination_apply_of_mem_supported k hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [G]
      rw [coeff_C_mul, coeff_map, coeff_projectCoeffs, Module.Basis.coord_apply,
        Algebra.smul_def, mul_comm]
    rw [← hsum, map_sum] at hf
    simp only [map_mul, extend_chart_map φ hc ι] at hf
    simp only [eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hf
    rw [← hsum]
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    apply map_dvd
    apply (hker _).mp
    apply MvPolynomial.ext
    intro m
    change (φ (G i)).coeff m = 0
    apply linearIndependent_iff'.mp (hlin B B.linearIndependent) T
      (fun j => (φ (G j)).coeff m) _ i hi
    have hm := congrArg (fun q : MvPolynomial τ L => q.coeff m) hf
    simpa only [coeff_sum, coeff_C_mul, coeff_map, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Algebra.smul_def, mul_comm (ι _)] using hm
  · rintro ⟨a,rfl⟩
    rw [map_mul, extend_chart_map φ hc ι, (hker H).mpr (dvd_refl _), map_zero, zero_mul]

#print axioms extend_kernel
end Buchi.S9
