import SpecializeRoot
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {k n d : ℕ} {Y : ℝ} {z : AA}

/-- House and integrality of a coefficient polynomial evaluated on the integer grid. -/
theorem evalHouse (p : Polynomial AA) (hk : p.natDegree ≤ k)
    (hc : ∀ i, i ≤ k → House (p.coeff i) d Y) (t : ℕ) :
    House (p.eval (t:AA)) d (k+1 + (Y + (k:ℝ) * t)) := by
  have h := hc 0 (Nat.zero_le _)
  have hy := h.nonneg
  refine ⟨h.pos,h.den.trans (Real.exp_le_exp.mpr ?_),?_,?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  · rw [eval_eq_sum_range' (Nat.lt_succ_of_le hk),Finset.mul_sum]
    apply IsIntegral.sum
    intro i hi
    rw [← mul_assoc]
    exact (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).integral.mul
      ((isIntegral_natCast t).pow i)
  intro σ
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hk),map_sum,Real.exp_add]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ Finset.range (k+1), Real.exp (Y+(k:ℝ)*t))
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast,Real.exp_add,
      Real.exp_nat_mul]
    apply mul_le_mul ((hc i hi').arch σ) _ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (by positivity)
      (show (t:ℝ) ≤ Real.exp t by linarith [Real.add_one_le_exp (t:ℝ)]) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) hi')
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((k:ℝ)+1)]) (by positivity)

/-- Uniformly on every point of an integer fiber of a monic relation. -/
theorem rootHouse (p : Fin n → Polynomial AA) (hk : ∀ j, (p j).natDegree ≤ k)
    (hc : ∀ j i, i ≤ k → House ((p j).coeff i) d Y) (t : ℕ)
    (he : z^n + ∑ j : Fin n, (p j).eval (t:AA) * z^j.val = 0) :
    House z d (n + (k+1 + (Y + (k:ℝ) * t))) := by
  have hn : 0 < n := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst n
    simp at he
  have h j := evalHouse (p j) (hk j) (hc j) t
  have h₀ := h ⟨0,hn⟩
  refine ⟨h₀.pos,h₀.den.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))),
    integralRoot _ (fun j => (h j).integral) he,?_⟩
  intro σ
  apply complexRoot (fun j => σ ((p j).eval (t:AA))) h₀.nonneg (fun j => (h j).arch σ)
  simpa only [map_add,map_sum,map_mul,map_pow,map_zero] using congrArg σ he

#print axioms rootHouse
end Buchi.S4.Window.NF
