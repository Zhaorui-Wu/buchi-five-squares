import FourLocalPivot

namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)
  (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
  (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)

include hab hac had hbc hbd hcd

theorem pair12 :
    P.quad a b c d + P.quad a b c (opp d) + P.quad a b (opp c) d +
      P.quad a b (opp c) (opp d) = P.dist a b := by
  rw [add_assoc (P.quad a b c d + _),P.split_tri a b c d hab hac had hbd hcd,
    P.split_tri a b (opp c) d hab hac had hbd hcd]
  exact P.split a b c hab hac hbc

theorem pair13 :
    P.quad a b c d + P.quad a b c (opp d) + P.quad a (opp b) c d +
      P.quad a (opp b) c (opp d) = P.dist a c := by
  rw [P.quad23 a b c d,P.quad23 a b c (opp d),P.quad23 a (opp b) c d,
    P.quad23 a (opp b) c (opp d)]
  exact P.pair12 a c b d hac hab had hbc.symm hcd hbd

theorem pair14 :
    P.quad a b c d + P.quad a b (opp c) d + P.quad a (opp b) c d +
      P.quad a (opp b) (opp c) d = P.dist a d := by
  rw [P.quad34 a b c d,P.quad34 a b (opp c) d,P.quad34 a (opp b) c d,
    P.quad34 a (opp b) (opp c) d]
  exact P.pair13 a b d c hab had hac hbd hbc hcd.symm

theorem pair23 :
    P.quad a b c d + P.quad a b c (opp d) + P.quad (opp a) b c d +
      P.quad (opp a) b c (opp d) = P.dist b c := by
  rw [P.quad12 a b c d hab hac had hbc hbd,P.quad12 a b c (opp d) hab hac had hbc hbd,
    P.quad12 (opp a) b c d hab hac had hbc hbd,P.quad12 (opp a) b c (opp d) hab hac had hbc hbd]
  exact P.pair13 b a c d hab.symm hbc hbd hac had hcd

theorem pair24 :
    P.quad a b c d + P.quad a b (opp c) d + P.quad (opp a) b c d +
      P.quad (opp a) b (opp c) d = P.dist b d := by
  rw [P.quad34 a b c d,P.quad34 a b (opp c) d,P.quad34 (opp a) b c d,
    P.quad34 (opp a) b (opp c) d]
  exact P.pair23 a b d c hab had hac hbd hbc hcd.symm

theorem pair34 :
    P.quad a b c d + P.quad a (opp b) c d + P.quad (opp a) b c d +
      P.quad (opp a) (opp b) c d = P.dist c d := by
  rw [P.quad23 a b c d,P.quad23 a (opp b) c d,P.quad23 (opp a) b c d,
    P.quad23 (opp a) (opp b) c d]
  exact P.pair24 a c b d hac hab had hbc.symm hcd hbd

#print axioms pair34
end
end Buchi.S2.FourBranch
