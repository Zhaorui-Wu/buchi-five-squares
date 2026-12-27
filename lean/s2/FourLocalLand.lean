import FourLocalChart

namespace Buchi.S2.FourBranch
noncomputable section
variable {K G : Type} [Field K] [CharZero K] [AddCommGroup G]
  (P : FourBranch K) (a b c d : Mark) (q T : G)

/-- Values of the map from the plane cubic at five fixed directions
    in the E-coordinates. No assumption on contact orders. -/
def Directions : Prop :=
  let h := P.quad a b c d
  let x := P.xy a b h
  let y := P.xy a c h
  let z := P.xy a d h
  (x = y → x = z → q = signed T (opp a) b c d) ∧
  (y = 0 → z = 0 → q = signed T a (opp b) c d) ∧
  (z = 0 → x = 0 → q = signed T a b (opp c) d) ∧
  (x = 0 → y = 0 → q = signed T a b c (opp d)) ∧
  ((stepR a b).constantCoeff*y = (stepR a c).constantCoeff*x →
   (stepR a b).constantCoeff*z = (stepR a d).constantCoeff*x →
     q = signed T (opp a) (opp b) (opp c) (opp d))

theorem directions_hit
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (he : Directions P a b c d q T) :
    (0 < P.quad (opp a) b c d → q = signed T (opp a) b c d) ∧
    (0 < P.quad a (opp b) c d → q = signed T a (opp b) c d) ∧
    (0 < P.quad a b (opp c) d → q = signed T a b (opp c) d) ∧
    (0 < P.quad a b c (opp d) → q = signed T a b c (opp d)) ∧
    (0 < P.quad (opp a) (opp b) (opp c) (opp d) →
      q = signed T (opp a) (opp b) (opp c) (opp d)) := by
  have hb : P.quad a b c d ≤ P.dist a b := by unfold quad tri; omega
  have hc : P.quad a b c d ≤ P.dist a c := by unfold quad tri; omega
  have hd : P.quad a b c d ≤ P.dist a d := by unfold quad tri; omega
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := he
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [P.quad12 (opp a) b c d hab hac had hbc hbd] at h
    have hx := P.axis_order b a c d hab.symm hbc hbd hac had h
    rw [← P.quad12 a b c d hab hac had hbc hbd] at hx
    exact e₀ (P.xy_equal a b c hab hac hbc _ hb hc hx.1)
      (P.xy_equal a b d hab had hbd _ hb hd hx.2)
  · have hx := P.axis_order a b c d hab hac had hbc hbd h
    exact e₁ (P.xy_zero _ _ hac _ hx.1) (P.xy_zero _ _ had _ hx.2)
  · rw [P.rotate] at h
    have hx := P.axis_order a c d b hac had hab hcd hbc.symm h
    rw [← P.rotate] at hx
    exact e₂ (P.xy_zero _ _ had _ hx.1) (P.xy_zero _ _ hab _ hx.2)
  · rw [P.rotate,P.rotate] at h
    have hx := P.axis_order a d b c had hab hac hbd.symm hcd.symm h
    rw [P.rotate] at hx
    exact e₃ (P.xy_zero _ _ hab _ hx.1) (P.xy_zero _ _ hac _ hx.2)
  · refine e₄ (P.xy_diag a b c hab hac _ hb hc (P.diagonal_order a b c d hab hac hbc h))
      (P.xy_diag a b d hab had _ hb hd ?_)
    rw [P.quad34] at h ⊢
    exact P.diagonal_order a b d c hab had hbd h

#print axioms directions_hit
end
end Buchi.S2.FourBranch
