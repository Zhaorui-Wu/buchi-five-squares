import Mathlib
import BranchRRMatch
import FourProjectLine

/-! Simultaneous first jets at one point. A line through the common
image yields the requisite hyperplane section; its pullback is nonzero
because a proportional pencil would have degree zero. -/
open AlgebraicFunctionFields.V Module PowerSeries
namespace Buchi.S2
open FourBranch
noncomputable section
variable {k F I : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    [IsAlgClosed k] [submoduleInProof_4 k F]
    {S U : Dv k F} {f g h : pImpl S}

theorem rr_nonconstant (hf : f.val ≠ 0) (hg : g.val ≠ 0)
    (hs : S = -(natDegreeBound k f.val ⊓ natDegreeBound k g.val))
    (hS : 0 < S.degree) (a : k) : (a • f + g).val ≠ 0 := by
  intro ha
  rw [Submodule.coe_add,Submodule.coe_smul_of_tower,Algebra.smul_def] at ha
  have he : g.val = algebraMap k F (-a) * f.val := by
    rw [map_neg,neg_mul]
    exact eq_neg_of_add_eq_zero_right ha
  have hn := left_ne_zero_of_mul (he ▸ hg : algebraMap k F (-a) * f.val ≠ 0)
  have hm : natDegreeBound k (algebraMap k F (-a)) = 0 := rangeIff_8.mpr ⟨_,rfl⟩
  rw [hs,he,mulEqEval hn hf,hm,zero_add,inf_idem,map_neg,pderivLeTotalDegree,neg_zero] at hS
  exact lt_irrefl _ hS

theorem rr_line (hf : f.val ≠ 0) (hg : g.val ≠ 0)
    (hs : S = -(natDegreeBound k f.val ⊓ natDegreeBound k g.val))
    (hS : 0 < S.degree)
    (p : I → valuationSubringInProof k F) (ι : I → F →ₐ[k] LaurentSeries k)
    (ho : ∀ i a, a ≠ 0 → (ι i a).order = (p i).valuationIdentity a)
    (x y z : k⟦X⟧) (τ : I → k⟦X⟧) (e n : I → ℕ)
    (hm : ∀ i, RRMatch f g h (p i) (ι i) (ho i) x y z (τ i) (e i))
    (hn : ∀ i, (n i : ℕ∞) = min (e i : ℕ∞) (τ i).order) :
    ∃ l : pImpl S, l.val ≠ 0 ∧ ∀ i, (n i : ℤ) ≤ S (p i) + (p i).valuationIdentity l.val := by
  obtain ⟨a,b,hab,hl⟩ : ∃ a b : k, a*x.constantCoeff + b*y.constantCoeff = 0 ∧
      (a • f + b • g).val ≠ 0 := by
    by_cases hx : x.constantCoeff = 0
    · exact ⟨1,0,by simp [hx],by simpa using hf⟩
    refine ⟨-y.constantCoeff / x.constantCoeff,1,?_,?_⟩
    · rw [div_mul_cancel₀ _ hx,one_mul,neg_add_cancel]
    · rw [one_smul]
      exact rr_nonconstant hf hg hs hS _
  refine ⟨_,hl,fun i => ?_⟩
  obtain ⟨ht,u,θ,hu,_,hx,hy,hz⟩ := hm i
  have hn' : n i ≤ e i := Nat.cast_le (α := ℕ∞) |>.mp ((hn i).le.trans (min_le_left _ _))
  have ht' : Van (τ i) (n i) := (hn i).le.trans (min_le_right _ _)
  have hv := line_jet hn' ht' ht hx hy hz a b 0 (by simpa using hab)
  have hw : Van (u * rrGerm S (p i) (ι i) (ho i) (a • f + b • g)) (n i) := by
    rw [map_add,map_smul,map_smul,PowerSeries.smul_eq_C_mul,PowerSeries.smul_eq_C_mul]
    rw [map_zero,zero_mul,add_zero] at hv
    convert hv using 1
    ring
  apply rrGerm_order _ _ (ι i) (ho i) _ hl
  intro j
  exact PowerSeries.nat_le_order_iff.mp (hw.cancel hu) _ j.isLt

#print axioms rr_line
end
end Buchi.S2
