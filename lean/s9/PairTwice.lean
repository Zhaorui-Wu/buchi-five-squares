import IteratedCharge
namespace Buchi.S9.Iterated
open MvPolynomial
noncomputable section
variable (k : Type) [CommRing k] (m p : ℕ) [Fact p.Prime]

def origin (b : Bool) : WittVector p (Dbl (PairSlots k m) m) :=
  WittVector.mk p fun j => C (originSlot k m b j)

/-- Translate the pair of original Witt vectors twice, with independent
    increment slots for each translation. -/
def twice : MvPolynomial (Increments m) k →+* Dbl (PairSlots k m) m :=
  eval₂Hom (C.comp (pairC k m)) fun i =>
    (origin k m p i.1 + vector p (PairSlots k m) m false i.1 +
      vector p (PairSlots k m) m true i.1).coeff i.2.val

theorem twice_eq : twice k m p = (compose p (PairSlots k m) m).comp (pairShift k m p) := by
  let ψ := compose p (PairSlots k m) m
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp [twice,pairShift,compose]
  · intro i
    have h0 (b) : WittVector.map ψ (baseWitt k m p b) = origin k m p b := by
      apply WittVector.ext
      intro j
      simp [ψ,compose,baseWitt,origin]
    have h1 (b) : WittVector.truncate (m+1) (WittVector.map ψ (incWitt k m p b)) =
        WittVector.truncate (m+1)
          (vector p (PairSlots k m) m false b + vector p (PairSlots k m) m true b) := by
      apply TruncatedWittVector.ext
      intro j
      rw [WittVector.coeff_truncate,WittVector.coeff_truncate]
      simp only [WittVector.map_coeff,incWitt,WittVector.coeff_mk,dite_eq_left j.isLt]
      simp only [ψ,compose,eval₂Hom_X']
    have h : WittVector.truncate (m+1) (WittVector.map ψ
        (baseWitt k m p i.1 + incWitt k m p i.1)) =
        WittVector.truncate (m+1) (origin k m p i.1 + vector p (PairSlots k m) m false i.1 +
          vector p (PairSlots k m) m true i.1) := by
      rw [add_assoc,map_add,map_add,h0,h1,← map_add]
    have h' := congrArg (fun y => y.coeff i.2) h
    rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at h'
    simp only [twice,pairShift,RingHom.comp_apply,eval₂Hom_X']
    exact h'.symm

theorem twice_charged (f : MvPolynomial (Increments m) k) (n : ℕ)
    (b : Both m →₀ ℕ) (hb : Finsupp.weight (bothCost p) b ≤ n) :
    (twice k m p f).coeff b ∈ Ideal.span (charged p f n) := by
  rw [twice_eq,RingHom.comp_apply]
  refine coeff_mem p _ (Ideal.span (charged p f n)) n ?_ b hb
  intro i _ hi
  apply Ideal.subset_span
  exact ⟨i,hi,rfl⟩

#print axioms twice_charged
end
end Buchi.S9.Iterated
