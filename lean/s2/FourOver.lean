import FourPlaneNorm

namespace Buchi.S2.FourKind
open WeierstrassCurve
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- A lift of a finite point in the last-coordinate chart. -/
def Over (r : FourKind) (u v w : K) (p : (r.curveOver K).Point) : Prop :=
  ∃ x y : K, ∃ h : (r.curveOver K).Nonsingular x y, p = .some _ _ h ∧ Lift r u v w x y

/-- The projective center of the signed pencil in the same chart. -/
def pivot (a b c d : Bool) (u v w : K) : Prop :=
  rootSign a u = rootSign d 1 ∧ rootSign b v = rootSign d 1 ∧ rootSign c w = rootSign d 1

end
end Buchi.S2.FourKind
