import FourDeck
import FourPivot
import FourPlaneOrders

open WeierstrassCurve PowerSeries
namespace Buchi.S2.FourBranch
open FourContacts FourKind
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] [Fintype ι]

theorem planeCut_of_lifts (P : ι → FourBranch K) (r : FourKind) (a b c d : Mark)
    (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hnz : ∀ i, mult P i ≠ 0 → residue P i d.1 ≠ 0)
    (t : K) (F : Ternary K)
    (hd : F.totalDegree ≤ (degree P - ∑ i, contact P a b c d i).toNat)
    (ha : Away r (onRoots t a.2 b.2 c.2 d.2 F))
    (Covers : ι → K → K → K → Prop)
    (hcover : ∀ i, (intersection P a b c d i).toNat ≠ 0 →
      ∃ u v w : K, Covers i u v w ∧ Over r u v w (planePoint P r a b c d i))
    (ho : ∀ (u v w x y : K⟦X⟧), FourKind.Lift r u v w x y →
      (coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) →
      Van (MvPolynomial.aeval (inPencil (algebraMap K _ t) a.2 b.2 c.2 d.2 u v w) F)
        ((if pivot a.2 b.2 c.2 d.2 u.constantCoeff v.constantCoeff w.constantCoeff then
          (degree P - ∑ i, contact P a b c d i).toNat else 0) +
          ∑ i with Covers i u.constantCoeff v.constantCoeff w.constantCoeff,
            (intersection P a b c d i).toNat)) :
    PlaneCut P a b c d (planePoint P r a b c d) (fourExtend K r r.signPoint) := by
  refine planeCut_of_orders P r a b c d hw hnz _ ((onRoots_degree _ _ _ _ _ _).trans hd) ha ?_
  intro u v w x y h ht hs
  apply deck_van h hs _ _ _ _ _ Covers (pivot_over K r a b c d) hcover
  intro f g j hl
  rw [eval_onRoots]
  exact ho f g j x y hl ht

#print axioms planeCut_of_lifts
end
end Buchi.S2.FourBranch
