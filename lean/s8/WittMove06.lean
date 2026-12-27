import VerticalSlots06
import ShiftOne
open WittVector Polynomial
namespace Arithmetic.WittCoordinateVanishing.Buchi06
noncomputable section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

def coords (x : K) : WittVector p (MvPolynomial Vert K) :=
  WittVector.mk p fun i => match i with
    | 0 => MvPolynomial.C x
    | j + 1 => if h : j < 21 then MvPolynomial.X (⟨(0,j),h⟩ : Vert) else 0

def moved (x : K) (i : Vert) : (MvPolynomial Vert K)[X] :=
  (WittVector.map C (coords p x) + teichmuller p (X : (MvPolynomial Vert K)[X])).coeff (i.1.2 + 1)

theorem moved_zero (x : K) (i : Vert) : (moved p x i).coeff 0 = MvPolynomial.X i := by
  rw [← Polynomial.constantCoeff_apply, moved, ← WittVector.map_coeff, map_add,
    map_teichmuller, Polynomial.constantCoeff_apply, coeff_X_zero, teichmuller_zero, add_zero]
  have he : WittVector.map Polynomial.constantCoeff (WittVector.map C (coords p x)) =
      coords p x := by
    apply WittVector.ext
    intro j
    simp
  rw [he, coords, WittVector.coeff_mk]
  change (if h : i.1.2 < 21 then MvPolynomial.X (⟨(0,i.1.2),h⟩ : Vert) else 0) = _
  rw [dif_pos i.2]
  exact congrArg MvPolynomial.X (Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl))

theorem moved_first (x : K) :
    moved p x (top 20) = C (MvPolynomial.X (top 20)) + (Buchi.S9.carry p x).map MvPolynomial.C := by
  have he : (Buchi.S9.carry p x).map MvPolynomial.C =
      Buchi.S9.carry p (MvPolynomial.C x : MvPolynomial Vert K) := by
    change (Polynomial.mapRingHom MvPolynomial.C) _ = _
    rw [Buchi.S9.carry, ← WittVector.map_coeff]
    simp [Buchi.S9.carry]
  rw [he]
  exact Buchi.S9.shiftOne p (MvPolynomial.C x) (coords p x) rfl

#print axioms moved_first
#print axioms moved_zero
end
end Arithmetic.WittCoordinateVanishing.Buchi06
