import FullShift

open Polynomial Buchi.S9
namespace Buchi.S10
noncomputable section
variable {k L : Type} [Field k] [Field L] (ρ : Slots k 21 →+* L)

/-- Evaluate the full first Witt vector while keeping the second vector
    as 22 ordinary polynomial variables, with its base slot at index 0. -/
def specializeS : PairSlots k 21 →+* MvPolynomial (Fin 22) L :=
  MvPolynomial.eval₂Hom (eval₂RingHom (MvPolynomial.C.comp ρ) (MvPolynomial.X 0))
    (fun i => MvPolynomial.X i.succ)

@[simp] theorem specializeS_first (a : Slots k 21) :
    specializeS ρ (MvPolynomial.C (C a)) = MvPolynomial.C (ρ a) := by
  simp [specializeS]

@[simp] theorem specializeS_slot (i : Fin 22) :
    specializeS ρ (originSlot k 21 true i.val) = MvPolynomial.X i := by
  cases i using Fin.cases <;> simp [specializeS,originSlot,coords]

end
end Buchi.S10
