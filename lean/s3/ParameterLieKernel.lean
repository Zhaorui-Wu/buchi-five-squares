import ParameterLieProduct

namespace Buchi.S3
noncomputable section

variable {k : Type*} [Field k]

private theorem lie_factor_linear {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (M N : V →ₗ[k] W)
    (h : ∀ x, M x = 0 → N x = 0) :
    ∃ B : W →ₗ[k] W, B.comp M = N := by
  obtain ⟨L,hL⟩ := (LinearMap.range M).subtype.exists_leftInverse_of_injective
    (LinearMap.range M).ker_subtype
  obtain ⟨R,hR⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  refine ⟨N.comp (R.comp L),LinearMap.ext ?_⟩
  intro x
  have hl : L (M x) = M.rangeRestrict x := DFunLike.congr_fun hL (M.rangeRestrict x)
  have hr : M (R (M.rangeRestrict x)) = M x :=
    congrArg Subtype.val (DFunLike.congr_fun hR (M.rangeRestrict x))
  simp only [LinearMap.comp_apply,hl]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub,hr,sub_self]

open Matrix

/-- Factorization through a product table is equivalent to preserving
its linear relations, even when the table has redundant rows. -/
theorem lie_factor_matrix {ι J : Type*} [Fintype ι] [Fintype J] (M N : Matrix ι J k) :
    (∃ B : Matrix ι ι k, B * M = N) ↔ ∀ x, M *ᵥ x = 0 → N *ᵥ x = 0 := by
  classical
  constructor
  · rintro ⟨B,rfl⟩ x hx
    rw [← mulVec_mulVec,hx,mulVec_zero]
  · intro h
    obtain ⟨B,hB⟩ := lie_factor_linear M.toLin' N.toLin' h
    refine ⟨Matrix.toLin'.symm B,Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hB]

theorem mem_parameterLieSpace_kernel [CharZero k] {a : ℕ} (A : LieMat a k) :
    A ∈ parameterLieSpace k a ↔ A.trace = 0 ∧
      ∀ x, lieTable k a *ᵥ x = 0 → lieTableAct A *ᵥ x = 0 :=
  (mem_parameterLieSpace_table A).trans (and_congr Iff.rfl (lie_factor_matrix _ _))

#print axioms mem_parameterLieSpace_kernel
end
end Buchi.S3
