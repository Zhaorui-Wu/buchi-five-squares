import FourProjectImplicit
import FourProjectArcSmooth
import FourLocalChart

/-! Match a projected formal branch up to its intersection multiplicity.
In one of the three two-coordinate projections, a ratio is a uniformizer.
Matching those two coordinates exactly leaves a linear factor times a unit
in the cubic relation, and hence matches the third to the required order. -/
open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem cubic_cycle (a b c d : Mark) (x y z : K⟦X⟧) :
    cubicForm a b c d x y z = cubicForm a c d b y z x := by
  unfold cubicForm
  ac_rfl

theorem project_jet (P : FourBranch K) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    {x y z : K⟦X⟧} (hc : cubicForm a b c d x y z = 0) (hr : NonRadial x y z)
    (t : K) (ht : t ≠ 0)
    (hx : P.xy a b (P.quad a b c d) = t*x.constantCoeff)
    (hy : P.xy a c (P.quad a b c d) = t*y.constantCoeff)
    (hz : P.xy a d (P.quad a b c d) = t*z.constantCoeff) :
    ∃ τ θ : K⟦X⟧, τ.constantCoeff = 0 ∧ θ.constantCoeff = t ∧
      Van (trim (P.delta a b) (P.quad a b c d) - θ*x.subst τ) (P.cubic a b c d).order.toNat ∧
      Van (trim (P.delta a c) (P.quad a b c d) - θ*y.subst τ) (P.cubic a b c d).order.toNat ∧
      Van (trim (P.delta a d) (P.quad a b c d) - θ*z.subst τ) (P.cubic a b c d).order.toNat := by
  let H := (P.cubic a b c d).order.toNat
  have h : Van (P.cubic a b c d) H :=
    ENat.natCast_toNat_le_self _
  unfold cubic at h
  have hs := arc_smooth a b c d hab hac had hbc hbd hcd hr
  unfold xy at hx hy hz
  rcases hr with h₁|h₂|h₃
  · exact match_first hc hs h ht hx hy hz h₁
  · rw [cubic_cycle] at h hc
    have hs' := arc_smooth a c d b hac had hab hcd hbc.symm hbd.symm
      (x := y) (y := z) (z := x) (.inl h₂)
    obtain ⟨τ,θ,hτ,hθ,hv,hw,hu⟩ := match_first hc hs' h ht hy hz hx h₂
    exact ⟨τ,θ,hτ,hθ,hu,hv,hw⟩
  · rw [cubic_cycle,cubic_cycle] at h hc
    have hs' := arc_smooth a d b c had hab hac hbd.symm hcd.symm hbc
      (x := z) (y := x) (z := y) (.inl h₃)
    obtain ⟨τ,θ,hτ,hθ,hw,hu,hv⟩ := match_first hc hs' h ht hz hx hy h₃
    exact ⟨τ,θ,hτ,hθ,hu,hv,hw⟩

#print axioms project_jet
end
end Buchi.S2.FourBranch
