import Mathlib

/-! A vector-space basis of integral elements controls the discriminant;
the basis need not span the full ring of integers over ℤ. -/
open NumberField Module
open scoped Classical
namespace Buchi.S4
noncomputable section
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

private theorem discr_multiple (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i)) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ b = (z:ℚ)^2 * (NumberField.discr K:ℚ) := by
  let u := integralBasis K
  let e := b.indexEquiv u
  let a := b.reindex e
  let t : Free.ChooseBasisIndex ℤ (𝓞 K) → 𝓞 K := fun i =>
    ⟨a i,by rw [show a i = b (e.symm i) from Basis.reindex_apply ..]; exact hi (e.symm i)⟩
  let P := (RingOfIntegers.basis K).toMatrix t
  have hP : u.toMatrix a = (algebraMap ℤ ℚ).mapMatrix P := by
    ext i j
    exact integralBasis_repr_apply K (t j) i
  have he : Algebra.discr ℚ b = (P.det:ℚ)^2 * (NumberField.discr K:ℚ) := by
    have h := Algebra.discr_of_matrix_vecMul u (u.toMatrix a)
    rw [Basis.toMatrix_map_vecMul,hP,← RingHom.map_det,algebraMap_int_eq] at h
    rw [NumberField.coe_discr,← Algebra.discr_reindex ℚ b e]
    simpa only [a,Basis.coe_reindex,Int.coe_castRingHom] using h
  refine ⟨P.det,fun hz => Algebra.discr_not_zero_of_basis ℚ b ?_,he⟩
  rw [he,hz]
  simp

private theorem det_bound (P : Matrix I I ℂ) (M : ℝ)
    (h : ∀ i j, ‖P i j‖ ≤ M) :
    ‖P.det‖ ≤ (Fintype.card I).factorial * M^(Fintype.card I) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => M^(Fintype.card I)) ?_).trans_eq ?_
  · intro σ _
    have hv : ‖∏ i, P (σ i) i‖ ≤ M^(Fintype.card I) := by
      rw [norm_prod]
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => norm_nonneg (P (σ i) i)) (fun i _ => h (σ i) i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs] using hv
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem discr_of_small_basis (b : Basis I ℚ K) (hi : ∀ i, IsIntegral ℤ (b i))
    {M : ℝ} (hb : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ M) :
    Real.sqrt |(discr K:ℝ)| ≤ (finrank ℚ K).factorial * M^(finrank ℚ K) := by
  obtain ⟨z,hz,he⟩ := discr_multiple b hi
  let e : I ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ K ℂ).symm)
  let P := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have h := congrArg norm (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e)
  rw [he,map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow,norm_pow,
    Complex.norm_intCast,Complex.norm_intCast] at h
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  refine le_trans (b := ‖P.det‖) ?_ ?_
  · rw [Real.sqrt_le_iff]
    exact ⟨norm_nonneg _,(le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hz')).trans_eq h⟩
  · rw [finrank_eq_card_basis b]
    exact det_bound P M (fun i j => hb (e j).toRingHom i)

#print axioms discr_of_small_basis
end
end Buchi.S4
