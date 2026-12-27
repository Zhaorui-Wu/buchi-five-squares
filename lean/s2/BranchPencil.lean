import BranchRRMatrix
import BranchLinear

/-! Base-point avoidance in a net. Among pencils (f, g+t h), at most
one slope t can fail at any zero of f relative to the common divisor. -/
open AlgebraicFunctionFields.V Module
namespace Buchi.S2
noncomputable section
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [submoduleInProof_4 k F] {S : Dv k F} {f g h : F}

theorem rrChoosePencil [Infinite k] (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hs : S = -(natDegreeBound k f ⊓ natDegreeBound k g ⊓ natDegreeBound k h))
    (hdeg : 0 < S.degree) :
    ∃ t : k, S = -(natDegreeBound k f ⊓ natDegreeBound k (g + algebraMap k F t * h)) ∧
      g + algebraMap k F t * h ≠ 0 ∧ f ≠ 0 ∧ h ∈ pImpl S := by
  let V := natDegreeBound k f + S
  let W (p : valuationSubringInProof k F) := pImpl (S - mvPolynomialEqAeval p)
  let a (t : k) := g + t • h
  let bad (p : ↥V.support) := {t : k | a t ∈ W p.val}
  have hbf (p : ↥V.support) : (bad p).Finite := by
    apply Set.Subsingleton.finite
    intro t ht u hu
    by_contra hne
    have h₁ : (t-u) • h ∈ W p.val := by
      rw [show (t-u) • h = a t - a u by unfold a; rw [sub_smul]; abel]
      exact (W p.val).sub_mem ht hu
    have h₂ : h ∈ W p.val := by
      simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using
        (W p.val).smul_mem (t-u)⁻¹ h₁
    have h₃ : g ∈ W p.val := by
      simpa only [a,add_sub_cancel_right] using
        (W p.val).sub_mem (show a t ∈ W p.val from ht) ((W p.val).smul_mem t h₂)
    have hv := Finsupp.mem_support_iff.mp p.property
    have hw := (addIff_4 hg).mp h₃ p.val
    have hz := (addIff_4 hh).mp h₂ p.val
    simp only [V,hs,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.inf_apply,
      Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.single_eq_same] at hv hw hz
    omega
  have hfin := Set.finite_iUnion hbf
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset hfin.toFinset
  have ht' (p : valuationSubringInProof k F) (hp : p ∈ V.support) : a t ∉ W p := by
    intro hm
    exact ht (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hm⟩))
  have hne : a t ≠ 0 := by
    have hv : 0 < V.degree := by rw [show V = _ from rfl,map_add,pderivLeTotalDegree,zero_add]; exact hdeg
    obtain ⟨p,hp⟩ : V.support.Nonempty := by
      by_contra! hn
      rw [Finsupp.degree_apply,hn,Finset.sum_empty] at hv
      exact lt_irrefl _ hv
    intro hx
    exact ht' p hp (hx.symm ▸ (W p).zero_mem)
  have hgm : g ∈ pImpl S := by
    rw [addIff_4 hg,hs,← sub_eq_add_neg,sub_nonneg]
    exact inf_le_left.trans inf_le_right
  have hhm : h ∈ pImpl S := by
    rw [addIff_4 hh,hs,← sub_eq_add_neg,sub_nonneg]
    exact inf_le_right
  have ham : a t ∈ pImpl S := (pImpl S).add_mem hgm ((pImpl S).smul_mem _ hhm)
  simp_rw [← Algebra.smul_def]
  refine ⟨t,?_,hne,hf,hhm⟩
  change S = -(natDegreeBound k f ⊓ natDegreeBound k (a t))
  have hval := (addIff_4 hne).mp ham
  ext p
  have hp := hval p
  have hfp : 0 ≤ V p := by
    simp only [V,hs,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.inf_apply]
    omega
  have hx : V p = 0 ∨ (natDegreeBound k (a t) + S) p = 0 := by
    by_cases hv : V p = 0
    · exact Or.inl hv
    right
    by_contra hpos
    apply ht' p (Finsupp.mem_support_iff.mpr hv)
    change a t ∈ pImpl (S - mvPolynomialEqAeval p)
    rw [addIff_4 hne,← add_sub_assoc,sub_nonneg]
    intro q
    by_cases he : q = p
    · subst q
      rw [Finsupp.single_eq_same]
      change 0 ≤ _ at hp
      omega
    rw [Finsupp.single_eq_of_ne he]
    exact hval q
  simp only [V,Finsupp.zero_apply,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.inf_apply] at hp hfp hx ⊢
  omega

open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

omit [submoduleInProof_4 AA D] in
theorem BranchList.mark_ne (h : BranchList b T P) (a c : Mark) (hac : a.1 ≠ c.1)
    (hp : 0 < degree P) : markValue b c - markValue b a ≠ 0 := by
  obtain ⟨p,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨ι,_,hw,_,hy⟩ := h.expansion p
  have hh (d : Mark) : emb ((P p).root d) = emb (P p).w * ι (markValue b d) := by
    unfold FourBranch.root markValue
    split <;> simp only [map_sub,map_neg,map_mul,map_natCast,hy] <;> ring
  have he : emb ((P p).root c - (P p).root a) = emb (P p).w * ι (markValue b c - markValue b a) := by
    rw [map_sub,hh,hh,map_sub,mul_sub]
  exact (branch_distance ι (P p).w _ _ hw ((P p).distinct a c hac) he).2

theorem BranchList.pencil (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (hcd : c.1 ≠ d.1) (hce : c.1 ≠ e.1) (hde : d.1 ≠ e.1)
    (hp : 0 < degree P) :
    ∃ t : AA, planeDivisor b a c d e = -(natDegreeBound AA (markValue b c - markValue b a) ⊓
        natDegreeBound AA (markValue b d - markValue b a +
          algebraMap AA D t * (markValue b e - markValue b a))) ∧
      markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a) ≠ 0 ∧
      markValue b c - markValue b a ≠ 0 ∧
      markValue b e - markValue b a ∈ pImpl (planeDivisor b a c d e) :=
  rrChoosePencil (h.mark_ne a c hac hp) (h.mark_ne a d had hp) (h.mark_ne a e hae hp)
    rfl (h.planeDivisor_pos a c d e hac had hae hcd hce hde hp)

theorem BranchList.pencil_matrix (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (hcd : c.1 ≠ d.1) (hce : c.1 ≠ e.1) (hde : d.1 ≠ e.1)
    (hp : 0 < degree P) :
    ∃ (t : AA) (U : Dv AA D)
      (w : Basis (Fin (planeDivisor b a c d e).degree.toNat) AA
        (pImpl (planeDivisor b a c d e+U)))
      (A B : Matrix (Fin (planeDivisor b a c d e).degree.toNat)
        (Fin (planeDivisor b a c d e).degree.toNat) AA),
      planeDivisor b a c d e = -(natDegreeBound AA (markValue b c - markValue b a) ⊓
        natDegreeBound AA (markValue b d - markValue b a +
          algebraMap AA D t * (markValue b e - markValue b a))) ∧
      markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a) ≠ 0 ∧
      markValue b c - markValue b a ≠ 0 ∧
      markValue b e - markValue b a ∈ pImpl (planeDivisor b a c d e) ∧
      U.degree = (genusImpl AA D : ℤ) - 1 ∧ pImpl U = ⊥ ∧
      ∀ j, (markValue b e - markValue b a) * (w j).val =
        (markValue b c - markValue b a) * (∑ i, algebraMap AA D (A i j) * (w i).val) +
        (markValue b d - markValue b a + algebraMap AA D t * (markValue b e - markValue b a)) *
          (∑ i, algebraMap AA D (B i j) * (w i).val) := by
  obtain ⟨t,hs,hg,hf,hh⟩ := h.pencil a c d e hac had hae hcd hce hde hp
  obtain ⟨U,w,A,B,he⟩ := rr_matrix hf hg hs hh
  exact ⟨t,U,w,A,B,hs,hg,hf,hh,he⟩

#print axioms BranchList.pencil_matrix
#print axioms rrChoosePencil
end
end Buchi.S2
