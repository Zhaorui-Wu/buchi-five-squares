import FullShift
import VerticalPairShift
import PlaneShift

open Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

section
variable {σ ι R : Type} [CommRing R]

/-- Kill the other variables, and name the remaining variables by ι. -/
theorem select_coeff (e : ι ↪ σ) (g : MvPolynomial σ R) (i : ι →₀ ℕ) :
    (g.killCompl e.injective).coeff i = g.coeff (i.mapDomain e) :=
  MvPolynomial.coeff_killCompl _

private theorem select_X (e : ι ↪ σ) (i : ι) :
    (MvPolynomial.X (e i) : MvPolynomial σ R).killCompl e.injective = MvPolynomial.X i := by
  simpa using MvPolynomial.killCompl_rename_app e.injective (MvPolynomial.X i :
    MvPolynomial ι R)

private theorem select_zero (e : ι ↪ σ) (i : σ) (h : i ∉ Set.range e) :
    (MvPolynomial.X i : MvPolynomial σ R).killCompl e.injective = 0 := by
  simp [MvPolynomial.killCompl,h]

def axis (R : Type) [CommRing R] (i : σ) : MvPolynomial σ R →+* R[X] :=
  (MvPolynomial.uniqueAlgEquiv R Unit).toRingHom.comp
    (MvPolynomial.killCompl (f := fun _ : Unit => i)
      (fun _ _ _ => Subsingleton.elim _ _)).toRingHom

theorem axis_coeff (i : σ) (f : MvPolynomial σ R) (n : ℕ) :
    (axis R i f).coeff n = f.coeff (Finsupp.single i n) := by
  change (MvPolynomial.uniqueAlgEquiv R Unit
    (f.killCompl (f := fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _))).coeff n = _
  erw [MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.coeff_killCompl,Finsupp.mapDomain_single]

theorem axis_C (i : σ) (r : R) : axis R i (MvPolynomial.C r) = C r := by
  simp [axis]

theorem axis_X [DecidableEq σ] (i j : σ) :
    axis R i (MvPolynomial.X j) = if j = i then X else 0 := by
  let e : Unit ↪ σ := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  change MvPolynomial.uniqueAlgEquiv R Unit
    ((MvPolynomial.X j : MvPolynomial σ R).killCompl e.injective) = _
  split
  · subst j
    rw [show (MvPolynomial.X i : MvPolynomial σ R).killCompl e.injective =
        MvPolynomial.X () from select_X e ()]
    simp
  · rename_i h
    rw [select_zero e j (by rintro ⟨u,hu⟩; exact h hu.symm),map_zero]
end

def vertIncr : Vert ↪ Increments 21 where
  toFun t := (false,(vertIndex.symm t).succ)
  inj' := by
    intro t u h
    apply vertIndex.symm.injective
    exact Fin.succ_injective _ (congrArg Prod.snd h)

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

private theorem project_full {R : Type} [CommRing R]
    (T : PairSlots k 21 →+* R) (φ : JetSlots k 21 →+* R)
    (c : PairSlots k 21 →+* R) (hc : ∀ r, φ (MvPolynomial.C r) = c r)
    (ht : ∀ r, T (pairC k 21 r) = c (pairC k 21 r))
    (hs : ∀ b j, j ≤ 21 → T (originSlot k 21 b j) =
      (WittVector.mk p (fun n => c (originSlot k 21 b n)) +
        WittVector.map φ (incWitt k 21 p b)).coeff j) :
    T = φ.comp (fullShift k p) := by
  apply pair_ext
  · intro r
    rw [RingHom.comp_apply,fullShift_ground,hc,ht]
  · intro b j hj
    have h : WittVector.map φ (baseWitt k 21 p b) =
        WittVector.mk p (fun n => c (originSlot k 21 b n)) := by
      apply WittVector.ext
      intro n
      exact hc _
    rw [RingHom.comp_apply, hs b j hj]
    have h' := fullShift_origin k p b ⟨j,Nat.lt_succ_of_le hj⟩
    change fullShift k p (originSlot k 21 b j) = _ at h'
    rw [h', ← h, ← map_add]
    rfl

private theorem vertical_select :
    verticalPairShift k p =
      (MvPolynomial.killCompl vertIncr.injective).toRingHom.comp (fullShift k p) := by
  let φ : JetSlots k 21 →+* VerticalSlots k :=
    (MvPolynomial.killCompl vertIncr.injective).toRingHom
  refine project_full (R := VerticalSlots k) k p (verticalPairShift k p) φ MvPolynomial.C
    (fun r => MvPolynomial.killCompl_C _ r) (verticalPair_ground k p) ?_
  intro b j hj
  cases b with
  | false =>
    have he : WittVector.map φ (incWitt k 21 p false) = verticalInc k p := by
      apply WittVector.ext
      intro n
      cases n with
      | zero =>
        rw [verticalInc,WittVector.verschiebung_coeff_zero]
        simp only [WittVector.map_coeff, incWitt,WittVector.coeff_mk,dite_eq_left (by decide : 0 < 21+1)]
        exact select_zero vertIncr (false,0) (by
          rintro ⟨i,h⟩
          exact Fin.succ_ne_zero _ (congrArg Prod.snd h))
      | succ n =>
        rw [verticalInc,WittVector.verschiebung_coeff_succ,WittVector.map_coeff,
          incWitt,WittVector.coeff_mk,aevalIdentity,WittVector.coeff_mk]
        by_cases hn : n < 21
        · rw [dite_eq_left (Nat.succ_lt_succ hn),dite_eq_left (show n < depInProof 1 21 0 from hn)]
          exact select_X vertIncr ⟨(0,n),hn⟩
        · rw [dite_eq_right (by omega : ¬ n+1 < 21+1),
            dite_eq_right (show ¬ n < depInProof 1 21 0 from hn),map_zero]
    rw [he]
    exact verticalPair_first k p j hj
  | true =>
    have he : WittVector.map φ (incWitt k 21 p true) = (0 : WittVector p (VerticalSlots k)) := by
      apply WittVector.ext
      intro n
      simp only [WittVector.map_coeff,incWitt,WittVector.coeff_mk,WittVector.zero_coeff]
      split
      · exact select_zero vertIncr _ (by rintro ⟨i,h⟩; cases h)
      · exact map_zero _
    rw [he,verticalPair_second]
    exact congrArg (fun z : WittVector p (VerticalSlots k) => z.coeff j)
      (add_zero (WittVector.mk p (fun n => MvPolynomial.C (originSlot k 21 true n)))).symm

theorem vertical_full (g : PairSlots k 21) (i : Vert →₀ ℕ) :
    (verticalPairShift k p g).coeff i =
      (fullShift k p g).coeff (i.mapDomain (fun t : Vert => (false,(vertIndex.symm t).succ))) := by
  rw [vertical_select]
  exact select_coeff vertIncr _ _

private theorem axis_inc (a b : Bool) :
    WittVector.map (axis (PairSlots k 21) (a,(0 : Fin 22))) (incWitt k 21 p b) =
      if b = a then WittVector.teichmuller p (X : (PairSlots k 21)[X]) else 0 := by
  apply WittVector.ext
  intro n
  cases n with
  | zero =>
    cases a <;> cases b <;> simp [incWitt,axis_X,WittVector.teichmuller_coeff_zero]
  | succ n =>
    have hne (h : n+1 < 21+1) : (⟨n+1,h⟩ : Fin 22) ≠ 0 := by
      intro h
      exact Nat.succ_ne_zero _ (congrArg Fin.val h)
    by_cases h : n+1 < 21+1
    · split <;> simp [incWitt,axis_X,h,hne h,WittVector.teichmuller_coeff_pos]
    · split <;> simp [incWitt,h,WittVector.teichmuller_coeff_pos]

private theorem wittShift_coords (R : Type) [CommRing R] (j : ℕ) (hj : j ≤ 21) :
    wittShift R 21 p (coords R 21 j) = (shifted R 21 p).coeff j := by
  cases j with
  | zero => simp [coords,wittShift]
  | succ j =>
    rw [coords,dite_eq_left (show j < 21 by omega)]
    exact shiftPositive R 21 p _

private theorem axis_other (b : Bool) (j : ℕ) :
    (WittVector.mk p (fun n => C (originSlot k 21 b n)) + 0).coeff j =
      C (originSlot k 21 b j) :=
  congrArg (fun z : WittVector p (PairSlots k 21)[X] => z.coeff j)
    (add_zero (WittVector.mk p (fun n => C (originSlot k 21 b n))))

private theorem xPair_select :
    xPairShift k p = (axis (PairSlots k 21) (false,0)).comp (fullShift k p) := by
  refine project_full (R := (PairSlots k 21)[X]) k p (xPairShift k p) _ C
    (axis_C _) ?_ ?_
  · intro a
    simp [pairC,xPair_first,wittShift]
  intro b j hj
  rw [axis_inc]
  cases b with
  | true =>
    rw [ite_eq_right (by decide),axis_other]
    cases j with
    | zero => simp [originSlot,coords,xPairShift,secondBaseShift]
    | succ j => simp [originSlot,coords,xPairShift,show j < 21 by omega]
  | false =>
    rw [ite_eq_left rfl]
    let ι : Slots k 21 →+* PairSlots k 21 := MvPolynomial.C.comp C
    let φ := mapRingHom ι
    have hz : WittVector.map φ (WittVector.mk p fun n => C (coords k 21 n)) =
        WittVector.mk p (fun n => C (originSlot k 21 false n)) := by
      apply WittVector.ext
      intro n
      simp [φ,ι,originSlot]
    have he : WittVector.map φ (shifted k 21 p) =
        WittVector.mk p (fun n => C (originSlot k 21 false n)) +
          WittVector.teichmuller p X := by
      rw [shifted,map_add,hz,WittVector.map_teichmuller]
      simp [φ]
    change xPairShift k p (MvPolynomial.C (C (coords k 21 j))) = _
    rw [xPair_first,wittShift_coords p k j hj]
    exact congrArg (fun z => z.coeff j) he

private theorem wittShift_select :
    wittShift (Slots k 21) 21 p =
      (axis (PairSlots k 21) (true,0)).comp (fullShift k p) := by
  refine project_full (R := (PairSlots k 21)[X]) k p (wittShift (Slots k 21) 21 p) _ C
    (axis_C _) ?_ ?_
  · intro a
    simp [pairC,wittShift]
  intro b j hj
  rw [axis_inc]
  cases b with
  | false =>
    rw [ite_eq_right (by decide),axis_other]
    simp [originSlot,wittShift]
  | true =>
    rw [ite_eq_left rfl]
    exact wittShift_coords p _ _ hj

theorem xPair_full (g : PairSlots k 21) (j : ℕ) :
    (xPairShift k p g).coeff j =
      (fullShift k p g).coeff (Finsupp.single (false,0) j) := by
  rw [xPair_select]
  exact axis_coeff _ _ _

theorem wittShift_full (g : PairSlots k 21) (j : ℕ) :
    (wittShift (Slots k 21) 21 p g).coeff j =
      (fullShift k p g).coeff (Finsupp.single (true,0) j) := by
  rw [wittShift_select]
  exact axis_coeff _ _ _

#print axioms vertical_full
#print axioms xPair_full
#print axioms wittShift_full
end
end Buchi.S9
