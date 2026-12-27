import BranchRRMatrix

/-! A zero of the determinantal representation in the chart Z ≠ 0
gives a common zero of two sections on the original curve. -/

open AlgebraicFunctionFields.V Module MvPolynomial
namespace Buchi.S2
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {S U : Dv k F} {f g h : F} {n : ℕ}
  {w : Basis (Fin n) k (pImpl (S+U))} {A B : Matrix (Fin n) (Fin n) k}
  {x y z : k}

private theorem rr_vector (hz : z ≠ 0) (hd : aeval ![x,y,z] (rrMatrix A B).det = 0) :
    ∃ v : Fin n → k, v ≠ 0 ∧ v = (x/z) • A.mulVec v + (y/z) • B.mulVec v := by
  rw [AlgHom.map_det] at hd
  change ((rrMatrix A B).map (aeval ![x,y,z])).det = 0 at hd
  have hM : (rrMatrix A B).map (aeval ![x,y,z]) = z • (1 : Matrix (Fin n) (Fin n) k)
      - x • A - y • B := by
    ext i j
    simp [rrMatrix,mul_comm]
  rw [hM] at hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,sub_eq_zero,sub_eq_iff_eq_add,add_comm] at he
  refine ⟨v,hv,?_⟩
  apply smul_right_injective _ hz
  dsimp only
  rw [he,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hz]

private theorem rr_syzygy
    (he : ∀ j, h * (w j).val = f * (∑ i, algebraMap k F (A i j) * (w i).val) +
      g * (∑ i, algebraMap k F (B i j) * (w i).val))
    (hz : z ≠ 0) (hd : aeval ![x,y,z] (rrMatrix A B).det = 0) :
    ∃ a b : pImpl (S+U), (a.val ≠ 0 ∨ b.val ≠ 0) ∧
      (f - algebraMap k F (x/z) * h) * a.val + (g - algebraMap k F (y/z) * h) * b.val = 0 := by
  obtain ⟨v,hv,hv'⟩ := rr_vector hz hd
  let L := (pImpl (S+U)).subtype.comp w.equivFun.symm.toLinearMap
  have hvL : L v ≠ 0 :=
    fun h0 => hv (w.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext h0))
  have hL (u : Fin n → k) : L u = ∑ i, algebraMap k F (u i) * (w i).val := by
    change (pImpl (S+U)).subtype (w.equivFun.symm u) = _
    rw [Basis.equivFun_symm_apply,map_sum]
    simp only [map_smul,Submodule.subtype_apply,Algebra.smul_def]
  have hmul (M : Matrix (Fin n) (Fin n) k) :
      L (M.mulVec v) = ∑ j, algebraMap k F (v j) *
        (∑ i, algebraMap k F (M i j) * (w i).val) := by
    simp only [hL,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrel : h * L v = f * L (A.mulVec v) + g * L (B.mulVec v) := by
    rw [hmul,hmul,hL,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_left_comm h,he i]
      ring
  have hlin := congrArg L hv'
  rw [map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def] at hlin
  refine ⟨w.equivFun.symm (A.mulVec v), w.equivFun.symm (B.mulVec v),?_,?_⟩
  · change L (A.mulVec v) ≠ 0 ∨ L (B.mulVec v) ≠ 0
    by_contra! hn
    exact hvL (by rw [hlin,hn.1,hn.2,mul_zero,mul_zero,zero_add])
  · change (f - _) * L (A.mulVec v) + (g - _) * L (B.mulVec v) = 0
    rw [hlin] at hrel
    linear_combination -hrel

private theorem rr_factor {a b : pImpl (S+U)}
    (hv : a.val ≠ 0 ∨ b.val ≠ 0) (hr : f * a.val + g * b.val = 0) :
    ∃ t : F, t ≠ 0 ∧ t * f ∈ pImpl (S+U) ∧ t * g ∈ pImpl (S+U) := by
  by_cases hf : f = 0
  · by_cases hg : g = 0
    · exact ⟨1,one_ne_zero,by simp [hf],by simp [hg]⟩
    have hb : b.val = 0 := (mul_eq_zero.mp (by simpa [hf] using hr : g*b.val = 0)).resolve_left hg
    have ha := hv.resolve_right (not_not.mpr hb)
    exact ⟨a.val/g,div_ne_zero ha hg,by simp [hf],by rw [div_mul_cancel₀ _ hg]; exact a.property⟩
  have hb : b.val ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at hr
    exact (hv.resolve_right (not_not.mpr h)) ((mul_eq_zero.mp hr).resolve_left hf)
  refine ⟨b.val/f,div_ne_zero hb hf,by rw [div_mul_cancel₀ _ hf]; exact b.property,?_⟩
  rw [show b.val/f*g = -a.val by
    apply mul_left_cancel₀ hf
    rw [← mul_assoc,mul_div_cancel₀ _ hf,mul_neg,mul_comm _ g]
    exact eq_neg_of_add_eq_zero_right hr]
  exact Submodule.neg_mem _ a.property

variable [IsAlgClosed k] [submoduleInProof_4 k F]

private theorem rr_tighten {t : F} (ht : t ≠ 0) {q : valuationSubringInProof k F}
    (hq : natDegreeBound k t q + U q < 0)
    (hf : f ∈ pImpl S) (htf : t*f ∈ pImpl (S+U)) :
    f ∈ pImpl (S - Finsupp.single q 1) := by
  by_cases hz : f = 0
  · simp [hz]
  rw [addIff_4 hz] at hf ⊢
  rw [addIff_4 (mul_ne_zero ht hz),mulEqEval ht hz] at htf
  intro p
  have hp := hf p
  have hp' := htf p
  by_cases he : q = p
  · subst p
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply,
      Finsupp.single_eq_same] at hp hp' ⊢
    omega
  · simpa only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.single_eq_of_ne (Ne.symm he),
      sub_zero] using hp

theorem rr_zero (hf : f ∈ pImpl S) (hg : g ∈ pImpl S) (hh : h ∈ pImpl S)
    (hu : pImpl U = ⊥)
    (he : ∀ j, h * (w j).val = f * (∑ i, algebraMap k F (A i j) * (w i).val) +
      g * (∑ i, algebraMap k F (B i j) * (w i).val))
    (hz : z ≠ 0) (hd : aeval ![x,y,z] (rrMatrix A B).det = 0) :
    ∃ q : valuationSubringInProof k F,
      f - algebraMap k F (x/z) * h ∈ pImpl (S - Finsupp.single q 1) ∧
      g - algebraMap k F (y/z) * h ∈ pImpl (S - Finsupp.single q 1) := by
  obtain ⟨a,b,hv,hr⟩ := rr_syzygy he hz hd
  obtain ⟨t,ht,htf,htg⟩ := rr_factor hv hr
  have hn : ¬ 0 ≤ natDegreeBound k t + U := by
    rw [← addIff_4 ht,hu,Submodule.mem_bot]
    exact ht
  obtain ⟨q,hq⟩ : ∃ q, natDegreeBound k t q + U q < 0 :=
    Classical.byContradiction fun hq => hn (fun q => le_of_not_gt (fun h => hq ⟨q,h⟩))
  have hs (c : k) : algebraMap k F c * h ∈ pImpl S := by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hh
  exact ⟨q,rr_tighten ht hq (Submodule.sub_mem _ hf (hs _)) htf,
    rr_tighten ht hq (Submodule.sub_mem _ hg (hs _)) htg⟩

#print axioms rr_zero
end
end Buchi.S2
