import FourLocalDirection

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem reduced_zero {f : K⟦X⟧} {h : ℕ}
    (he : Van (X^h*f) (h+1)) : f.constantCoeff = 0 := by
  apply order_ne_zero_iff_constCoeff_eq_zero.mp
  intro hz
  rw [Van,order_mul,order_X_pow,hz,add_zero] at he
  have hn : h+1 ≤ h := by exact_mod_cast he
  omega

variable (P : FourBranch K)

def xy (a b : Mark) (h : ℕ) : K := (trim (P.delta a b) h).constantCoeff

theorem xy_zero (a b : Mark) (hab : a.1 ≠ b.1) (h : ℕ) (hh : h < P.dist a b) :
    P.xy a b h = 0 := by
  apply reduced_zero (h := h)
  rw [trim_eq ((P.van_delta a b hab).weaken hh.le)]
  exact (P.van_delta a b hab).weaken hh

theorem xy_unit (a b : Mark) (hab : a.1 ≠ b.1) :
    P.xy a b (P.dist a b) ≠ 0 := by
  intro hz
  have h := trim_eq (P.van_delta a b hab)
  have he := congrArg PowerSeries.order h
  rw [order_mul,order_X_pow,delta,← P.ord_dist a b hab] at he
  have hn := one_le_order_iff_constCoeff_eq_zero.mpr hz
  have ht : (P.dist a b : ℕ∞)+1 ≤ (P.dist a b : ℕ∞) :=
    le_trans (add_le_add le_rfl hn) he.le
  have hf : P.dist a b + 1 ≤ P.dist a b := by exact_mod_cast ht
  omega

theorem chart_nonzero (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (had : a.1 ≠ d.1) :
    let h := P.quad a b c d
    P.xy a b h ≠ 0 ∨ P.xy a c h ≠ 0 ∨ P.xy a d h ≠ 0 := by
  dsimp [quad,tri]
  rcases min_choice (min (P.dist a b) (P.dist a c)) (P.dist a d) with h|h <;> rw [h]
  · rcases min_choice (P.dist a b) (P.dist a c) with h|h <;> rw [h]
    · exact .inl (P.xy_unit a b hab)
    · exact .inr (.inl (P.xy_unit a c hac))
  · exact .inr (.inr (P.xy_unit a d had))

theorem xy_equal (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) (h : ℕ) (hb : h ≤ P.dist a b) (hc : h ≤ P.dist a c)
    (he : h < P.dist b c) : P.xy a b h = P.xy a c h := by
  symm
  apply sub_eq_zero.mp
  unfold xy
  rw [← map_sub]
  apply reduced_zero (h := h)
  rw [mul_sub,trim_eq ((P.van_delta a c hac).weaken hc),
    trim_eq ((P.van_delta a b hab).weaken hb)]
  simp only [delta,sub_sub_sub_cancel_right]
  exact (P.van_delta b c hbc).weaken he

theorem xy_diag (a b c : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (h : ℕ) (hb : h ≤ P.dist a b) (hc : h ≤ P.dist a c)
    (he : Van (P.cross a b c) (h+1)) :
    (stepR a b).constantCoeff*P.xy a c h = (stepR a c).constantCoeff*P.xy a b h := by
  apply sub_eq_zero.mp
  unfold xy
  rw [← map_mul,← map_mul,← map_sub]
  apply reduced_zero (h := h)
  rw [mul_sub,mul_left_comm (X^h) (stepR a b),mul_left_comm (X^h) (stepR a c),
    trim_eq ((P.van_delta a c hac).weaken hc),trim_eq ((P.van_delta a b hab).weaken hb)]
  exact he

#print axioms chart_nonzero
end
end Buchi.S2.FourBranch
