import BranchRRTwist

/-! The multiplication pencil on a curve. The minimal pole allowance
forces any kernel vector to be a multiple of the Koszul relation by
an element of the zero section space of the twist. -/
open AlgebraicFunctionFields.V Module
namespace Buchi.S2
noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    {S U : Dv k F} {f g : F}

def rrTimes (U : Dv k F) (hm : f ∈ pImpl S) :
    pImpl (S+U) →ₗ[k] pImpl (S+(S+U)) where
  toFun a := ⟨f * a.val, mulMemAdd_2 hm a.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def rrPencil (U : Dv k F) (hm : f ∈ pImpl S) (hn : g ∈ pImpl S) :
    (pImpl (S+U) × pImpl (S+U)) →ₗ[k] pImpl (S+(S+U)) :=
  (rrTimes U hm).coprod (rrTimes U hn)

theorem rrPencil_apply (U : Dv k F) (hm : f ∈ pImpl S) (hn : g ∈ pImpl S)
    (p : pImpl (S+U) × pImpl (S+U)) :
    (rrPencil U hm hn p).val = f * p.1.val + g * p.2.val := rfl

variable [IsAlgClosed k] [submoduleInProof_4 k F]

theorem rrPencil_mem (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g)) :
    f ∈ pImpl S ∧ g ∈ pImpl S := by
  rw [addIff_4 hf,addIff_4 hg,hs,← sub_eq_add_neg,← sub_eq_add_neg,sub_nonneg,sub_nonneg]
  exact ⟨inf_le_left,inf_le_right⟩

theorem rrPencil_injective (hu : pImpl U = ⊥) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g))
    (hm : f ∈ pImpl S) (hn : g ∈ pImpl S) :
    Function.Injective (rrPencil U hm hn) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p he
  have hz : f * p.1.val + g * p.2.val = 0 := congrArg Subtype.val he
  let z := p.2.val / f
  have hz₁ : z * f = p.2.val := div_mul_cancel₀ _ hf
  have hz₂ : z * g = -p.1.val := by
    apply mul_right_cancel₀ hf
    rw [mul_right_comm,hz₁,neg_mul,mul_comm _ g,mul_comm _ f]
    exact eq_neg_of_add_eq_zero_right hz
  have hzero : z = 0 := by
    by_contra hz'
    have h₁ : z * f ∈ pImpl (S+U) := hz₁.symm ▸ p.2.property
    have h₂ : z * g ∈ pImpl (S+U) := hz₂.symm ▸ Submodule.neg_mem _ p.1.property
    rw [addIff_4 (mul_ne_zero hz' hf),mulEqEval hz' hf] at h₁
    rw [addIff_4 (mul_ne_zero hz' hg),mulEqEval hz' hg] at h₂
    have hv : z ∈ pImpl U := by
      apply (addIff_4 hz').mpr
      intro q
      have ha := h₁ q
      have hb := h₂ q
      simp only [hs,Finsupp.zero_apply,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.inf_apply]
        at ha hb ⊢
      omega
    rw [hu,Submodule.mem_bot] at hv
    exact hz' hv
  rw [hzero,zero_mul] at hz₁ hz₂
  exact Prod.ext (Subtype.ext (neg_eq_zero.mp hz₂.symm)) (Subtype.ext hz₁.symm)

theorem rrPencil_bijective (hd : U.degree = (genusImpl k F : ℤ) - 1)
    (hu : pImpl U = ⊥) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g))
    (hm : f ∈ pImpl S) (hn : g ∈ pImpl S) :
    Function.Bijective (rrPencil U hm hn) := by
  have h := rrPencil_injective hu hf hg hs hm hn
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  have h₁ := rrTwist_rank hd hu hf hm
  have h₂ := rrTwist_rank hd hu (mul_ne_zero hf hf) (mulMemAdd_2 hm hm)
  rw [add_assoc S S U,map_add] at h₂
  rw [finrank_prod]
  omega

#print axioms rrPencil_bijective
end
end Buchi.S2
