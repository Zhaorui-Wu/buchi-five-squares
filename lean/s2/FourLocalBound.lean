import FourLocalUnit

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem minor_rotate (a b c d : Mark) : P.minor a b c d = P.minor a c d b := by
  unfold minor
  ac_rfl

theorem minor_swap (a b c d : Mark) : P.minor a b c d = -P.minor b a c d := by
  unfold minor stepR delta
  ring

theorem score_swap (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) : P.score a b c d = P.score b a c d := by
  unfold score
  rw [P.quad12 a b c d hab hac had hbc hbd,
    P.quad12 (opp a) b c d hab hac had hbc hbd,
    P.quad12 a (opp b) c d hab hac had hbc hbd,
    P.quad12 a b (opp c) d hab hac had hbc hbd,
    P.quad12 a b c (opp d) hab hac had hbc hbd,
    P.quad12 (opp a) (opp b) (opp c) (opp d) hab hac had hbc hbd]
  ac_rfl

/-- Local lower bound at every normalized branch. The only coordinate
    used as a unit may be chosen after specializing the branch. -/
theorem minor_bound (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) :
    Van (P.minor a b c d) (P.score a b c d) := by
  rcases P.val_exists a b c hab hac hbc with ha|hb|hc
  · exact P.van_unit a b c d ha hab hac had hbc hbd hcd
  · rw [P.minor_swap,P.score_swap a b c d hab hac had hbc hbd]
    exact (P.van_unit b a c d hb hab.symm hbc hbd hac had hcd).neg
  · rw [P.minor_rotate,P.rotate_score,P.minor_swap,
      P.score_swap a c d b hac had hab hcd hbc.symm]
    exact (P.van_unit c a d b hc hac.symm hcd hbc.symm had hab hbd.symm).neg

#print axioms minor_bound
end
end Buchi.S2.FourBranch
