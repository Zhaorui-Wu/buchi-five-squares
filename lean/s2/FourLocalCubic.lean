import FourBranchExact

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def trim (f : K⟦X⟧) (h : ℕ) : K⟦X⟧ := by
  classical
  exact if he : X^h ∣ f then Classical.choose he else 0

omit [CharZero K] in
theorem trim_eq {f : K⟦X⟧} {h : ℕ} (he : Van f h) : X^h * trim f h = f := by
  have hd := X_pow_dvd_iff.mpr (nat_le_order_iff.mp he)
  rw [trim,dite_eq_left hd]
  exact (Classical.choose_spec hd).symm

def cubicForm (a b c d : Mark) (x y z : K⟦X⟧) : K⟦X⟧ :=
  stepR a b*(y*z^2-z*y^2) + stepR a c*(z*x^2-x*z^2) + stepR a d*(x*y^2-y*x^2)

variable (P : FourBranch K)

def cubic (a b c d : Mark) : K⟦X⟧ :=
  let h := P.quad a b c d
  cubicForm a b c d (trim (P.delta a b) h) (trim (P.delta a c) h) (trim (P.delta a d) h)

theorem cubic_raw (a b c d : Mark) :
    cubicForm a b c d (P.delta a b) (P.delta a c) (P.delta a d) =
      -2 * P.w * P.minor a b c d := by
  unfold cubicForm minor
  linear_combination
    (stepR a c*P.delta a d-stepR a d*P.delta a c)*P.common a b +
    (stepR a d*P.delta a b-stepR a b*P.delta a d)*P.common a c +
    (stepR a b*P.delta a c-stepR a c*P.delta a b)*P.common a d

theorem cubic_eq (a b c d : Mark) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) :
    X^(3*P.quad a b c d) * P.cubic a b c d = -2 * P.w * P.minor a b c d := by
  let h := P.quad a b c d
  have hb := trim_eq ((P.van_delta a b hab).weaken (m := h) (by unfold h quad tri; omega))
  have hc := trim_eq ((P.van_delta a c hac).weaken (m := h) (by unfold h quad tri; omega))
  have hd := trim_eq ((P.van_delta a d had).weaken (m := h) (by unfold h quad tri; omega))
  rw [← P.cubic_raw,← hb,← hc,← hd,Nat.mul_comm 3,pow_mul]
  unfold cubic cubicForm h
  ring

variable {ι : Type} [Fintype ι] (S : ι → FourBranch K)

theorem cubic_order (hm : Degree S (degree S)) (hq : MinorBound S)
    (hw : ∀ i, (S i).w ≠ 0) (a b c d : Mark)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1)
    (i : ι) :
    (((S i).cubic a b c d).order.toNat : ℤ) = mult S i +
      (S i).quad (opp a) b c d + (S i).quad a (opp b) c d +
      (S i).quad a b (opp c) d + (S i).quad a b c (opp d) +
      (S i).quad (opp a) (opp b) (opp c) (opp d) := by
  have hn := (S i).minor_ne a b c d hab hac had hbc hbd hcd
  have hc := (S i).cubic_eq a b c d hab hac had
  have hcn : (S i).cubic a b c d ≠ 0 := by
    intro he
    rw [he,mul_zero] at hc
    have hn₂ : (-2 : K⟦X⟧) ≠ 0 := by
      intro hz
      have hz' := congrArg PowerSeries.constantCoeff hz
      rw [map_neg,map_ofNat,map_zero] at hz'
      norm_num at hz'
    exact mul_ne_zero (mul_ne_zero hn₂ (hw i)) hn hc.symm
  have ho := congrArg PowerSeries.order hc
  have hu : order (-2:K⟦X⟧) = 0 := by
    by_contra hh
    have hz := order_ne_zero_iff_constCoeff_eq_zero.mp hh
    rw [map_neg,map_ofNat] at hz
    norm_num at hz
  rw [order_mul,order_X_pow,order_mul,order_mul,hu,zero_add,
    exact_order S hm hq a b c d hab hac had hbc hbd hcd i] at ho
  have he := congrArg ENat.toNat ho
  rw [ENat.toNat_add (ENat.natCast_ne_top _) (order_eq_top.not.mpr hcn),
    ENat.toNat_add (order_eq_top.not.mpr (hw i)) (ENat.natCast_ne_top _),
    ENat.toNat_natCast,ENat.toNat_natCast] at he
  unfold score at he
  unfold mult
  omega

#print axioms cubic_order
end
end Buchi.S2.FourBranch
