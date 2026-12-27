import DoubleWitt

open Polynomial
namespace Buchi.S9
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

/-- Translate both Witt vectors in the actual nested polynomial ring. -/
def fullShift : PairSlots k 21 →+* JetSlots k 21 :=
  let z := fun b j => (baseWitt k 21 p b + incWitt k 21 p b).coeff j
  let T : Slots k 21 →+* JetSlots k 21 :=
    MvPolynomial.eval₂Hom
      (eval₂RingHom (MvPolynomial.C.comp (pairC k 21)) (z false 0))
      (fun i => z false (i.val+1))
  MvPolynomial.eval₂Hom (eval₂RingHom T (z true 0)) (fun i => z true (i.val+1))

theorem fullShift_origin (b : Bool) (j : Fin 22) :
    fullShift k p (originSlot k 21 b j.val) =
      (baseWitt k 21 p b + incWitt k 21 p b).coeff j.val := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | zero => cases b <;> simp [fullShift, originSlot, coords]
  | succ j => cases b <;> simp [fullShift, originSlot, coords, show j < 21 by omega]

theorem fullShift_ground (r : k) :
    fullShift k p (pairC k 21 r) = MvPolynomial.C (pairC k 21 r) := by
  simp [fullShift, pairC]

#print axioms fullShift_origin
#print axioms fullShift_ground
end
end Buchi.S9
