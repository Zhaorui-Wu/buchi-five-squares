import SelectShift
import RepeatShift
import FirstCut
import ScaledVertical

open MvPolynomial
open scoped Polynomial
namespace Buchi.S9
noncomputable section
variable {k E D : Type} [Field k] [Field E] [Field D] (p : ℕ) [Fact p.Prime]

private def firstSlots : Fin 21 ↪ Increments 21 where
  toFun i := (true,i.succ)
  inj' := by
    intro i j h
    exact Fin.succ_injective _ (congrArg Prod.snd h)

/-- The second increment of the joint index has only positive W slots. -/
private theorem first_select (f : MvPolynomial (Increments 21) k)
    (a : Increments 21 →₀ ℕ) (Q : MvPolynomial (Fin 21) (BoxSlots k 21))
    (hQ : ∀ b, flattenPair k 21 (Q.coeff b) =
      (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a b)) :
    MvPolynomial.map (flattenPair k 21) Q =
      killCompl firstSlots.injective (fullShift k p ((pairShift k 21 p f).coeff a)) := by
  apply MvPolynomial.ext
  intro b
  rw [coeff_map,hQ,select_coeff,repeat_shift,← Finsupp.mapDomain_comp]
  rfl

private theorem first_tail (y : D) (w : WittVector p D) (hw : w.coeff 0 = 0) (i : ℕ) :
    (WittVector.teichmuller p y + w).coeff (i+1) = w.coeff (i+1) := by
  have h (j : ℕ) : (WittVector.teichmuller p y).coeff j = 0 ∨ w.coeff j = 0 := by
    cases j with
    | zero => exact Or.inr hw
    | succ j => exact Or.inl (WittVector.teichmuller_coeff_pos p y _ (Nat.succ_pos j))
  rw [WittVector.coeff_add_of_disjoint _ _ _ h,
    WittVector.teichmuller_coeff_pos p y _ (Nat.succ_pos i),zero_add]

private theorem first_select_eval (r : (Slots k 21)[X] →+* D) (z u : Fin 21 → D)
    (F : PairSlots k 21) :
    eval₂Hom (eval₂Hom r z) u (killCompl firstSlots.injective (fullShift k p F)) =
      eval₂Hom r (addY p z u) F := by
  let φ : JetSlots k 21 →+* D :=
    (eval₂Hom (eval₂Hom r z) u).comp (killCompl firstSlots.injective).toRingHom
  have hc (a : PairSlots k 21) : φ (C a) = eval₂Hom r z a := by
    simp [φ]
  have h0 (i : Increments 21) (hi : i ∉ Set.range firstSlots) : φ (X i) = 0 := by
    have h : (X i : JetSlots k 21).killCompl firstSlots.injective = 0 := by
      rw [killCompl,aeval_X,dite_eq_right hi]
    exact (congrArg (eval₂Hom (eval₂Hom r z) u) h).trans (map_zero _)
  have hx (i : Fin 21) : φ (X (true,i.succ)) = u i := by
    have h := killCompl_rename_app firstSlots.injective
      (X i : MvPolynomial (Fin 21) (PairSlots k 21))
    rw [rename_X] at h
    change eval₂Hom (eval₂Hom r z) u (killCompl firstSlots.injective (X (firstSlots i))) = _
    rw [h,eval₂Hom_X']
  have hfalse : WittVector.map φ (incWitt k 21 p false) = (0 : WittVector p D) := by
    apply WittVector.ext
    intro n
    simp only [WittVector.map_coeff,incWitt,WittVector.coeff_mk,WittVector.zero_coeff]
    split
    · exact h0 _ (by rintro ⟨i,h⟩; cases h)
    · exact map_zero _
  have htrue : WittVector.map φ (incWitt k 21 p true) = positiveWitt p u := by
    apply WittVector.ext
    intro n
    cases n with
    | zero =>
      exact h0 (true,0) (by
        rintro ⟨i,h⟩
        exact Fin.succ_ne_zero _ (congrArg Prod.snd h))
    | succ j =>
      by_cases hj : j < 21
      · simp only [WittVector.map_coeff,incWitt,WittVector.coeff_mk,positiveWitt,
          dite_eq_left hj,dite_eq_left (Nat.succ_lt_succ hj)]
        exact hx ⟨j,hj⟩
      · simp [incWitt,positiveWitt,hj,show ¬ j+1 < 22 by omega]
  let y := r Polynomial.X
  have hz : WittVector.map φ (baseWitt k 21 p true) =
      WittVector.teichmuller p y + positiveWitt p z := by
    apply WittVector.ext
    intro n
    cases n with
    | zero =>
      rw [WittVector.add_coeff_zero,WittVector.teichmuller_coeff_zero]
      simp [baseWitt,hc,originSlot,coords,positiveWitt,y]
    | succ j =>
      rw [first_tail p y _ rfl]
      by_cases hj : j < 21 <;>
        simp [baseWitt,hc,originSlot,coords,positiveWitt,hj]
  suffices φ.comp (fullShift k p) = eval₂Hom r (addY p z u)
      from DFunLike.congr_fun this F
  apply pair_ext
  · intro a
    rw [RingHom.comp_apply,fullShift_ground,hc]
    simp [pairC]
  · intro b j hj
    have he := fullShift_origin k p b ⟨j,Nat.lt_succ_of_le hj⟩
    change fullShift k p (originSlot k 21 b j) = _ at he
    rw [RingHom.comp_apply,he]
    change (WittVector.map φ (baseWitt k 21 p b + incWitt k 21 p b)).coeff j = _
    rw [map_add]
    cases b with
    | false =>
      rw [hfalse,add_zero]
      simp [baseWitt,hc,originSlot]
    | true =>
      rw [htrue,hz,add_assoc]
      cases j with
      | zero => simp [WittVector.add_coeff_zero,positiveWitt,originSlot,coords,y]
      | succ j =>
        have hw : (positiveWitt p z + positiveWitt p u).coeff 0 = 0 := by
          simp [WittVector.add_coeff_zero,positiveWitt]
        rw [first_tail p y _ hw]
        simp [originSlot,coords,show j < 21 by omega,addY]

/-- Evaluation at the affine chart z_hom = 1. The first vector and y
    may be specialized by any ring homomorphism; the W slots add in Witt. -/
theorem first_eval (r : (Slots k 21)[X] →+* E) (g : E →+* D) (z u : Fin 21 → D)
    (f : MvPolynomial (Increments 21) k) (a : Increments 21 →₀ ℕ)
    (Q : MvPolynomial (Fin 21) (BoxSlots k 21))
    (hQ : ∀ b, flattenPair k 21 (Q.coeff b) =
      (Iterated.twice k 21 p f).coeff (Iterated.jointIndex a b)) :
    eval₂Hom ((eval₂Hom (g.comp r) z).comp (flattenPair k 21)) u Q =
      eval₂Hom (g.comp r) (addY p z u) ((pairShift k 21 p f).coeff a) := by
  rw [← eval₂Hom_map_hom,first_select p f a Q hQ,first_select_eval]

#print axioms first_eval
end
end Buchi.S9
