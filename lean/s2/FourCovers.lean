import FourPlaneNorm

namespace Buchi.S2.FourBranch
noncomputable section
open FourKind
variable {K : Type} [Field K] [CharZero K]

/-- Which lift represents the divided direction of a branch?
At the centre the tangent replaces the vanishing coordinate triple. -/
def Covers (R : FourBranch K) (a b c d : Mark) (u v w : K) : Prop :=
  let h := R.quad a b c d
  let x := rootSign b.2 v - rootSign a.2 u
  let y := rootSign c.2 w - rootSign a.2 u
  let z := rootSign d.2 (1:K) - rootSign a.2 u
  (x = 0 ∧ y = 0 ∧ z = 0 ∧ isDiagonal R a b c d) ∨
    ∃ t : K, t ≠ 0 ∧ R.xy a b h = t*x ∧ R.xy a c h = t*y ∧ R.xy a d h = t*z

end
end Buchi.S2.FourBranch
