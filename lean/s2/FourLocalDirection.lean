import FourBranchIntersection

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K] (P : FourBranch K)

theorem axis_order (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (hn : 0 < P.quad a (opp b) c d) :
    P.quad a b c d < P.dist a c ∧ P.quad a b c d < P.dist a d := by
  unfold quad tri at *
  have hb : 0 < P.dist a (opp b) := by omega
  have hc : 0 < P.dist a c := by omega
  have hd : 0 < P.dist a d := by omega
  by_cases h : 0 < P.dist a b
  · have h₁ : ¬ 0 < P.dist a (c.1,!c.2) := fun he =>
      hbc (P.unique_split a b c hab h hb hc he)
    have h₂ : ¬ 0 < P.dist a (d.1,!d.2) := fun he =>
      hbd (P.unique_split a b d hab h hb hd he)
    have he : P.dist a b + P.dist a (opp b) = P.budget a := P.total' a b hab
    have he' := P.total' a c hac
    have he'' := P.total' a d had
    omega
  · omega

theorem equal_val (a b : Mark) (h : 0 < P.dist a b) (h' : 0 < P.dist (opp a) (opp b)) :
    (P.val a).constantCoeff = (P.val b).constantCoeff := by
  have he (c : Mark) : P.root c-P.root (opp c) = 2*P.val c := by
    have ho := P.opp_val c
    unfold val at ho ⊢
    change P.root (opp c) + c.1.val*P.w = _ at ho
    linear_combination -ho
  have hc (c : Mark) := congrArg PowerSeries.constantCoeff (he c)
  simp only [map_sub,map_mul,map_ofNat] at hc
  linear_combination (hc b - hc a - P.residue_eq a b h + P.residue_eq _ _ h') / 2

theorem diagonal_order (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    (hn : 0 < P.quad (opp a) (opp b) (opp c) (opp d)) :
    Van (P.cross a b c) (P.quad a b c d+1) := by
  unfold quad tri at *
  have hb : 0 < P.dist (opp a) (opp b) := by omega
  have hc : 0 < P.dist (opp a) (opp c) := by omega
  have hb' := (P.van_delta (opp a) (opp b) hab).weaken hb
  have hc' := (P.van_delta (opp a) (opp c) hac).weaken hc
  by_cases hz : min (min (P.dist a b) (P.dist a c)) (P.dist a d) = 0
  · rw [hz,zero_add]
    have he : P.cross a b c = stepR a c*P.delta (opp a) (opp b) -
        stepR a b*P.delta (opp a) (opp c) := by
      rw [P.opp_both,P.opp_both,cross]
      ring
    rw [he]
    exact (hb'.left _).sub (hc'.left _)
  have hu : (P.val a).constantCoeff ≠ 0 := by
    have he := P.val_exists a b c hab hac hbc
    rw [← P.equal_val a b (by omega) hb,← P.equal_val a c (by omega) hc] at he
    tauto
  exact P.van_cross a b c hu _ _ ((P.van_delta a b hab).weaken (by omega))
    ((P.van_delta a c hac).weaken (by omega)) hb' hc'

#print axioms diagonal_order
end
end Buchi.S2.FourBranch
