import BoxToJets

open MvPolynomial
namespace Buchi.S9
noncomputable section

variable {E D L : Type} [Field E] [Field D] [Field L] (p : ℕ)

def scaleY (t : L) (y : Fin 21 → L) : Fin 21 → L :=
  fun i => t ^ rawSide p i * y i

def addY [Fact p.Prime] (z u : Fin 21 → L) : Fin 21 → L :=
  fun j => (positiveWitt p z + positiveWitt p u).coeff (j.val+1)

/-- Scale both positive vectors by the same Teichmüller scalar. -/
theorem addY_scale [Fact p.Prime] (t : L) (z u : Fin 21 → L) :
    addY p (scaleY p t z) (scaleY p t u) = scaleY p t (addY p z u) := by
  have h (y : Fin 21 → L) : positiveWitt p (scaleY p t y) =
      Buchi.Witt.scaleSlots p t (positiveWitt p y) := by
    apply WittVector.ext
    intro i
    cases i with
    | zero => simp [positiveWitt, Buchi.Witt.scaleSlots]
    | succ i =>
      by_cases hi : i < 21 <;>
        simp [positiveWitt, Buchi.Witt.scaleSlots, hi, scaleY, rawSide]
  funext j
  unfold addY
  rw [h, h, Buchi.Witt.scale_add]
  rfl

/-- Coefficient extension and weighted substitution on the positive slots. -/
def baseY (ε : E →+* D) (t : D) :
    MvPolynomial (Fin 21) E →+* MvPolynomial (Fin 21) D :=
  eval₂Hom (C.comp ε) (fun i => C (t ^ rawSide p i) * X i)

theorem eval_baseY (ε : E →+* D) (t : D) (g : D →+* L) (y : Fin 21 → L)
    (f : MvPolynomial (Fin 21) E) :
    eval₂Hom g y (baseY p ε t f) = eval₂Hom (g.comp ε) (scaleY p (g t) y) f := by
  suffices (eval₂Hom g y).comp (baseY p ε t) =
      eval₂Hom (g.comp ε) (scaleY p (g t) y) from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [baseY]
  · intro i
    simp [baseY,scaleY]

#print axioms addY_scale
#print axioms eval_baseY
end
end Buchi.S9
