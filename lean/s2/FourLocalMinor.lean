import FourLocalDet

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

/-- The unnormalised projection minor det(r,E,rE), with E = r*z. -/
def minor (a b c d : Mark) : K⟦X⟧ :=
  stepR a b*(stepR a d-stepR a c)*P.delta a c*P.delta a d +
  stepR a c*(stepR a b-stepR a d)*P.delta a d*P.delta a b +
  stepR a d*(stepR a c-stepR a b)*P.delta a b*P.delta a c

def term (a b c d : Mark) : K⟦X⟧ :=
  stepR a b*((P.delta a c*P.delta a d)*P.cross a c d)

theorem cramer (a b c d : Mark) :
    2*P.val a*P.minor a b c d = P.term a b c d+P.term a c d b+P.term a d b c := by
  unfold minor term cross
  linear_combination
    stepR a c*stepR a d*(P.delta a c-P.delta a d)*P.common a b +
    stepR a d*stepR a b*(P.delta a d-P.delta a b)*P.common a c +
    stepR a b*stepR a c*(P.delta a b-P.delta a c)*P.common a d

theorem minor_flip (a b c d : Mark) :
    P.minor a b c d =
      stepR a b*(P.delta (opp a) b)*P.cross a c d +
      stepR a c*(P.delta (opp a) c)*P.cross a d b +
      stepR a d*(P.delta (opp a) d)*P.cross a b c := by
  simp only [minor,cross,opp_delta]
  ring

theorem van_flip (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) : Van (P.minor a b c d) (P.quad (opp a) b c d) := by
  rw [P.minor_flip]
  unfold quad tri
  refine Van.add (Van.add ?_ ?_) ?_
  · exact (((P.van_delta (opp a) b hab).weaken (by omega)).left _).right _
  · exact (((P.van_delta (opp a) c hac).weaken (by omega)).left _).right _
  · exact (((P.van_delta (opp a) d had).weaken (by omega)).left _).right _

theorem van_term (a b c d : Mark) (ha : (P.val a).constantCoeff ≠ 0)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) :
    Van (P.term a b c d) (P.dist a c + P.dist a d +
      (P.quad a b c d + P.quad (opp a) (opp b) (opp c) (opp d))) := by
  apply Van.left
  refine ((P.van_delta a c hac).mul (P.van_delta a d had)).mul ?_
  apply P.van_cross a c d ha <;> unfold quad tri
  · exact (P.van_delta a c hac).weaken (by omega)
  · exact (P.van_delta a d had).weaken (by omega)
  · exact (P.van_delta (opp a) (opp c) hac).weaken (by omega)
  · exact (P.van_delta (opp a) (opp d) had).weaken (by omega)

#print axioms van_term
end
end Buchi.S2.FourBranch
