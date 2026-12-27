import Mathlib

namespace Buchi.S2.ProjectChoice
open IntermediateField MvPolynomial
noncomputable section

variable {E : Type} [Field E] [CharZero E] (F : IntermediateField ℚ E) (a : Fin 5 → E)

def restrictCoords : Fin 5 → adjoin F (Set.range a) :=
  fun i => ⟨a i, subset_adjoin F _ (Set.mem_range_self i)⟩

theorem restrictCoords_gen :
    adjoin F (Set.range (restrictCoords F a)) = ⊤ := by
  apply lift_injective (adjoin F (Set.range a))
  rw [lift_adjoin, lift_top, ← Set.range_comp]
  rfl

theorem restrictCoords_eval (p : MvPolynomial (Fin 5) ℤ) :
    (aeval (restrictCoords F a) p : E) = aeval a p := by
  let L := adjoin F (Set.range a)
  let e : L →ₐ[ℤ] E := L.val.restrictScalars ℤ
  exact comp_aeval_apply (restrictCoords F a) e p

theorem restrictCoords_zero (p : MvPolynomial (Fin 5) ℤ) :
    aeval (restrictCoords F a) p = 0 ↔ aeval a p = 0 := by
  rw [← restrictCoords_eval F a p]
  exact Subtype.ext_iff

#print axioms restrictCoords_gen
#print axioms restrictCoords_zero
end
end Buchi.S2.ProjectChoice
