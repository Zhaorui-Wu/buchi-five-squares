import ProjectionFactor
import ProjectChoiceCount
open Real
noncomputable section
namespace Buchi.S2.ProjectionFactor
open ProjectChoice

/-- The eliminant coefficient bound (P), with β = B' from §2. -/
def W (m : ℕ) (β : ℝ) :=
  ((m+8).factorial:ℝ) * exp (8*β + 24*m) * (1 + 17*(U m:ℝ)^4)^(8*m)

variable {m : ℕ}

theorem log_factorial (hm : 2^21 ≤ m) :
    log ((m+8).factorial:ℝ) ≤ 4*m*log m := by
  have h₁ : m+8 ≤ 2*m := by omega
  have h₂ : m+8 ≤ m^2 := h₁.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have h₃ := (Nat.factorial_le_pow (m+8)).trans
    ((Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (pow_pos (by omega : 0 < m) 2) h₁))
  apply (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr h₃)).trans
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem log_radical (hm : 2^21 ≤ m) :
    log (1 + 17*(U m:ℝ)^4) ≤ 40*log m := by
  have hm₁ : 1 ≤ m := by omega
  have hU : U m ≤ m^3 := by
    have hk : 522*m^2 ≤ m*m^2 := Nat.mul_le_mul_right _ (by omega)
    unfold U
    nlinarith [one_le_pow₀ hm₁ (n := 2)]
  have hb : 1 + 17*(U m)^4 ≤ m^40 := by
    have hp := Nat.pow_le_pow_left hU 4
    rw [← pow_mul] at hp
    have h1 : 1 ≤ m^(3*4) := one_le_pow₀ hm₁
    apply le_trans _ (Nat.pow_le_pow_right hm₁ (by decide : 3*4+1 ≤ 40))
    rw [pow_succ' m (3*4)]
    exact le_trans (by omega : 1 + 17*(U m)^4 ≤ 18*m^(3*4))
      (Nat.mul_le_mul_right _ (by omega))
  have hb' : 1 + 17*(U m:ℝ)^4 ≤ (m:ℝ)^40 := by exact_mod_cast hb
  apply (log_le_log (by positivity) hb').trans
  rw [log_pow,Nat.cast_ofNat]

theorem log_binomial (hm : 2^21 ≤ m) :
    (((16*m:ℕ):ℝ)+1)^2 * log 2 ≤ 201*(m:ℝ)^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h : (((16*m:ℕ):ℝ)+1) ≤ 17*m := by push_cast; linarith
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
    (show log 2 ≤ 694/1000 by linarith [Real.log_two_lt_d9])
    (by linarith [Real.log_two_gt_d9]) (by positivity)).trans
  nlinarith [sq_nonneg (m:ℝ)]

/-- The loss of the Kronecker substitution together with all three
factors of (P), including the extra 1 in the coefficient parameter. -/
theorem budget_P (hm : 2^21 ≤ m) (β : ℝ) :
    (((16*m:ℕ):ℝ)+1)^2 * log 2 + log (W m β) + 1 ≤ (m:ℝ)^3 + 8*β := by
  have h₀ : (550:ℝ) ≤ m := by exact_mod_cast (by omega : 550 ≤ m)
  have hm' : (0:ℝ) < m := by linarith
  have hlog : (m:ℝ)*log m ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self hm'.le) hm'.le
  have hc : 201*(m:ℝ)^2 + 324*(m:ℝ)^2 + 24*m + 1 ≤ (m:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (m:ℝ))]
  have hf : (0:ℝ) < (m+8).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (m+8))
  rw [W,log_mul (by positivity) (by positivity),log_mul hf.ne' (exp_pos _).ne',log_exp,
    log_pow,Nat.cast_mul 8 m,Nat.cast_ofNat]
  linarith only [hc,hlog,log_binomial hm,log_factorial hm,
    mul_le_mul_of_nonneg_left (log_radical hm) hm'.le]

#print axioms budget_P
end Buchi.S2.ProjectionFactor
