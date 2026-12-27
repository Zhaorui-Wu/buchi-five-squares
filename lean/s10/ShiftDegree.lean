import SecondDegree
import SlotBound
import AllCoeff

open MvPolynomial Buchi.S9
namespace Buchi.S10
noncomputable section
variable {k L : Type} [Field k] [Field L] (p : ℕ) [Fact p.Prime] (ρ : Slots k 21 →+* L)
local notation "P" => p^21

def sp (v : Increments 21 → L) : JetSlots k 21 →+* MvPolynomial (Fin 22) L :=
  (eval (fun i => C (v i))).comp (MvPolynomial.map (specializeS ρ))

omit [Fact p.Prime] in
private theorem const_le (d : ℕ) (y : L) : C y ∈ globalB L (bWt p) d := by
  apply (global_mem_iff ..).mpr
  exact fun i hi => ((global_mem_iff ..).mp (global_const (bWt p) y) i hi).trans (Nat.zero_le d)

private theorem sp_add (b : Bool) (j : Fin 22)
    (V W : WittVector p (MvPolynomial (Fin 22) L))
    (hv : ∀ i : Fin 22, V.coeff i.val ∈ globalB L (bWt p) (secondDegree p (b,i)))
    (hw : ∀ (i u : ℕ), i ≤ j.val → W.coeff i ∈ globalB L (bWt p) u) :
    (V+W).coeff j.val ∈ globalB L (bWt p) (secondDegree p (b,j)) := by
  cases b
  · have hv' (i : ℕ) (hi : i ≤ j.val) : V.coeff i ∈ globalB L (bWt p) (0*p^i) := by
      rw [Nat.zero_mul]
      exact hv ⟨i,hi.trans_lt j.isLt⟩
    have h := shift_slot_bound_const p (bWt p) V W j 0 hv' (fun i hi => hw i _ hi)
    rw [Nat.zero_mul] at h
    exact h
  · exact shift_slot_bound p (bWt p) V W j (fun i hi => hv ⟨i,hi.trans_lt j.isLt⟩)
      (fun i hi => hw i _ hi)


theorem sp_X (v : Increments 21 → L) (i : Increments 21) :
    sp ρ v (pairShift k 21 p (X i)) ∈ globalB L (bWt p) (secondDegree p i) := by
  rw [pairShift, eval₂Hom_X']
  change (WittVector.map (sp ρ v) (baseWitt k 21 p i.1 + incWitt k 21 p i.1)).coeff i.2.val ∈ _
  rw [map_add]
  obtain ⟨b,j⟩ := i
  refine sp_add p b j _ _ ?_ ?_
  · intro l
    rw [WittVector.map_coeff,baseWitt,WittVector.coeff_mk]
    simp only [sp,RingHom.comp_apply,map_C,eval_C]
    cases b
    · rw [originSlot, ite_eq_right (by decide), specializeS_first]
      exact const_le p _ _
    · rw [specializeS_slot,global_mem_iff,support_X]
      simp [secondDegree,Finsupp.weight_single]
  · intro n u hn
    rw [WittVector.map_coeff,incWitt,WittVector.coeff_mk,dite_eq_left (hn.trans_lt j.isLt)]
    simpa [sp] using const_le p u (v (b,⟨n,hn.trans_lt j.isLt⟩))

theorem contact_degree [Infinite L] (f : MvPolynomial (Increments 21) k)
    (hr : ∀ u ∈ f.support, Finsupp.weight (rawWt p) u ≤ 2*A*P)
    (he : ∀ u ∈ f.support, 1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A*P)
    (i : Increments 21 →₀ ℕ) :
    specializeS ρ ((pairShift k 21 p f).coeff i) ∈ globalB L (bWt p) (d*P) := by
  rw [← coeff_map]
  apply all_coeff
  intro v
  apply weighted_subst (secondDegree p) (bWt p) ((sp ρ v).comp (pairShift k 21 p)) _ (sp_X p ρ v)
  · exact fun u hu => second_degree p u (hr u hu) (he u hu)
  · intro a
    simp only [RingHom.comp_apply,pairShift,eval₂Hom_C]
    simpa [sp,pairC] using global_const (bWt p) (ρ (C (Polynomial.C a)))

#print axioms contact_degree
#print axioms sp_X
end
end Buchi.S10
