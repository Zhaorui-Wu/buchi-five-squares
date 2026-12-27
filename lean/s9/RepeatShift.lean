import FullShift
import PairTwice

open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {R ι : Type} [CommRing R]

/-- The outer variables are the first translation, the inner ones the second. -/
private def tag : ι ⊕ ι → Bool × ι :=
  Sum.elim (Prod.mk false) (Prod.mk true)

private def mergeShifts : MvPolynomial ι (MvPolynomial ι R) →+* MvPolynomial (Bool × ι) R :=
  (rename tag).toRingHom.comp (sumRingEquiv R ι ι).symm.toRingHom

private theorem merge_coeff (g : MvPolynomial ι (MvPolynomial ι R)) (a b : ι →₀ ℕ) :
    (mergeShifts g).coeff
      (a.mapDomain (fun i => (false,i)) + b.mapDomain (fun i => (true,i))) =
      (g.coeff a).coeff b := by
  have hinj : Function.Injective (tag (ι := ι)) := by
    rintro (x|x) (y|y) <;> simp [tag]
  have he : a.mapDomain (fun i => (false,i)) + b.mapDomain (fun i => (true,i)) =
      (a.sumElim b).mapDomain tag := by
    rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl
  change (rename tag ((sumRingEquiv R ι ι).symm g)).coeff _ = _
  rw [he, coeff_rename_mapDomain _ hinj]
  obtain ⟨u, rfl⟩ := (sumRingEquiv R ι ι).surjective g
  rw [RingEquiv.symm_apply_apply]
  simp [sumRingEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]

open Iterated
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

private def onFirst : JetSlots k 21 →+* Dbl (PairSlots k 21) 21 :=
  mergeShifts.comp (MvPolynomial.map (fullShift k p))

private theorem onFirst_base (b : Bool) :
    WittVector.truncate 22 (WittVector.map (onFirst k p) (baseWitt k 21 p b)) =
      WittVector.truncate 22 (origin k 21 p b + vector p (PairSlots k 21) 21 true b) := by
  let ψ : JetSlots k 21 →+* Dbl (PairSlots k 21) 21 := mergeShifts.comp C
  have h : WittVector.map ψ (baseWitt k 21 p b + incWitt k 21 p b) =
      origin k 21 p b + vector p (PairSlots k 21) 21 true b := by
    rw [map_add]
    congr 1
    · apply WittVector.ext
      intro j
      simp [ψ, mergeShifts, baseWitt, origin]
    · apply WittVector.ext
      intro j
      by_cases hj : j < 22 <;> simp [ψ, mergeShifts, tag, incWitt, vector, hj]
  rw [← h]
  apply TruncatedWittVector.ext
  intro j
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  simp only [WittVector.map_coeff, baseWitt, WittVector.coeff_mk, onFirst, ψ,
    RingHom.comp_apply, MvPolynomial.map_C, fullShift_origin k p b j]

private theorem onFirst_inc (b : Bool) :
    WittVector.map (onFirst k p) (incWitt k 21 p b) =
      vector p (PairSlots k 21) 21 false b := by
  apply WittVector.ext
  intro j
  by_cases hj : j < 22 <;> simp [onFirst, mergeShifts, tag, incWitt, vector, hj]

private theorem onFirst_pair : (onFirst k p).comp (pairShift k 21 p) = twice k 21 p := by
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp [onFirst, pairShift, twice, fullShift_ground, mergeShifts]
  · intro i
    have h : WittVector.truncate 22 (WittVector.map (onFirst k p)
        (baseWitt k 21 p i.1 + incWitt k 21 p i.1)) =
        WittVector.truncate 22 (origin k 21 p i.1 +
          vector p (PairSlots k 21) 21 false i.1 + vector p (PairSlots k 21) 21 true i.1) := by
      rw [map_add, map_add, onFirst_base, onFirst_inc, ← map_add, add_right_comm]
    have he := congrArg (fun u => u.coeff i.2) h
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at he
    simp only [RingHom.comp_apply, pairShift, twice, eval₂Hom_X']
    exact he

/-- Repeating the translation on an extracted coefficient is the joint
    coefficient with the old increment tagged false and the new one true. -/
theorem repeat_shift (f : MvPolynomial (Increments 21) k) (a b : Increments 21 →₀ ℕ) :
    (fullShift k p ((pairShift k 21 p f).coeff a)).coeff b =
      (twice k 21 p f).coeff
        (a.mapDomain (fun i => (false,i)) + b.mapDomain (fun i => (true,i))) := by
  rw [← onFirst_pair, RingHom.comp_apply, onFirst, RingHom.comp_apply, merge_coeff,
    MvPolynomial.coeff_map]

#print axioms repeat_shift
end
end Buchi.S9
