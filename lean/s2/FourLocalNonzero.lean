import FourLocalBound

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem delta_ne (a b : Mark) (hab : a.1 ≠ b.1) : P.delta a b ≠ 0 := by
  have h := P.ord_dist a b hab
  intro he
  change _ = (P.delta a b).order at h
  rw [he,order_zero] at h
  exact ENat.natCast_ne_top _ h

theorem stepR_ne (a b : Mark) (hab : a.1 ≠ b.1) : (stepR a b : K⟦X⟧) ≠ 0 := by
  intro he
  have ho : (stepR a b : K⟦X⟧).order = 0 := index_order hab
  rw [he,order_zero] at ho
  exact ENat.natCast_ne_top 0 ho.symm

theorem cross_ne (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    P.cross a b c ≠ 0 := by
  intro he
  have h₀ : stepR a c * P.delta a b * P.delta (opp b) (opp c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (stepR_ne _ _ hac) (P.delta_ne a b hab))
      (P.delta_ne _ _ hbc)
  apply h₀
  have h : P.delta (opp b) (opp c) =
      -(P.delta a c-P.delta a b+2*(stepR a c-stepR a b)*P.w) := by
    rw [P.opp_both]
    unfold delta stepR
    ring
  rw [h]
  unfold cross at he
  linear_combination stepR a c*P.common a b - stepR a b*P.common a c +
    (2*P.val a+P.delta a c+2*stepR a c*P.w)*he

def collinear (a b c d : Mark) : K⟦X⟧ :=
  (stepR a d-stepR a c)*P.delta a b +
  (stepR a b-stepR a d)*P.delta a c +
  (stepR a c-stepR a b)*P.delta a d

theorem det_defect (a b c d : Mark) :
    P.minor a b c d * P.defect a =
      -(P.delta a b*P.delta a c*P.delta a d*P.collinear a b c d) := by
  unfold minor collinear
  linear_combination
    (stepR a d-stepR a c)*P.delta a c*P.delta a d*P.common a b +
    (stepR a b-stepR a d)*P.delta a d*P.delta a b*P.common a c +
    (stepR a c-stepR a b)*P.delta a b*P.delta a c*P.common a d

/-- Eliminating the fourth entry from the minor and the linear
    collinearity relation leaves the product of two forbidden factors. -/
theorem minor_ne (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    P.minor a b c d ≠ 0 := by
  intro he
  have hl := P.det_defect a b c d
  rw [he,zero_mul,eq_comm,neg_eq_zero] at hl
  have hh := (mul_eq_zero.mp hl).resolve_left
    (mul_ne_zero (mul_ne_zero (P.delta_ne _ _ hab) (P.delta_ne _ _ hac)) (P.delta_ne _ _ had))
  have hn : stepR c d * stepR d b * P.delta b c * P.cross a b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (stepR_ne _ _ hcd) (stepR_ne _ _ hbd.symm))
      (P.delta_ne _ _ hbc)) (P.cross_ne _ _ _ hab hac hbc)
  apply hn
  rw [show (stepR c d : K⟦X⟧) = stepR a d - stepR a c by unfold stepR; ring,
    show (stepR d b : K⟦X⟧) = stepR a b - stepR a d by unfold stepR; ring,
    show P.delta b c = P.delta a c - P.delta a b by unfold delta; ring]
  unfold collinear at hh
  unfold minor at he
  unfold cross
  linear_combination
    (stepR a b*(stepR a d-stepR a c)*P.delta a c +
      stepR a c*(stepR a b-stepR a d)*P.delta a b)*hh -
    (stepR a c-stepR a b)*he

#print axioms minor_ne
end
end Buchi.S2.FourBranch
