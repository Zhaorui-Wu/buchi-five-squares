import FourPlaneLift
import FourPlaneArc
import FourPowerPoint

open WeierstrassCurve PowerSeries
namespace Buchi.S2.FourBranch
open PlaneBalance FourContacts FourKind
noncomputable section
variable {K ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] [Fintype ι]

/-- Test the restriction by its total vanishing on the four conjugate lifts.
The jet test accounts for collisions of arbitrary numbers of source branches. -/
theorem planeCut_of_orders (P : ι → FourBranch K) (r : FourKind) (a b c d : Mark)
    (hw : FourWindow r a.1 b.1 c.1 d.1)
    (hnz : ∀ i, mult P i ≠ 0 → residue P i d.1 ≠ 0)
    (G : Ternary K) (hd : G.totalDegree ≤ (degree P - ∑ i, contact P a b c d i).toNat)
    (ha : Away r G)
    (ho : ∀ (u v w x y : K⟦X⟧), FourKind.Lift r u v w x y → (coeff 1 x ≠ 0 ∨ coeff 1 y ≠ 0) →
      ∀ hs : (r.curveOver K).Nonsingular x.constantCoeff y.constantCoeff,
      Van (MvPolynomial.aeval ![u,v,w] (deckProduct G))
        (weight (degree P - ∑ i, contact P a b c d i).toNat
          (signed (fourExtend K r r.signPoint) a b c d)
          (fun i => (intersection P a b c d i).toNat)
          (planePoint P r a b c d) (.some _ _ hs))) :
    PlaneCut P a b c d (planePoint P r a b c d) (fourExtend K r r.signPoint) := by
  obtain ⟨A,B,hne,hdg,he⟩ := four_norm r _ G hd ha
  refine ⟨_,hne,hdg,?_⟩
  have ht : signed (fourExtend K r r.signPoint) a b c d ≠ 0 := by
    unfold signed parity
    split <;> simp [four_sign_ne_zero]
  apply mem_of_orders _ ht _ _ (planePoint_nonzero P r a b c d hw hnz) A B
  intro p _ hp
  obtain ⟨x,y,hxy,⟨hs,rfl⟩,hu⟩ := r.powerPoint p hp
  obtain ⟨u,v,w,hl⟩ := r.series_lift hxy
  refine ⟨x,y,hxy,⟨hs,rfl⟩,hu,?_⟩
  let : CharZero K⟦X⟧ := ⟨fun m n h => Nat.cast_injective (R := K)
    (by simpa using congrArg PowerSeries.constantCoeff h)⟩
  rw [he _ u v w x y hl]
  exact ho u v w x y hl hu hs

#print axioms planeCut_of_orders
end
end Buchi.S2.FourBranch
