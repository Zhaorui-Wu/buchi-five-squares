import Mathlib

namespace Buchi.S2.Singular
open Real
noncomputable section

private theorem large_budget {b n L : ℝ} (hb : 2 ≤ b) (hn : n ≤ 2*b)
    (hn0 : 0 ≤ n) (hl : 1 ≤ L) :
    n*(n+3*b+L-3) ≤ b^8*(L+1) := by
  have hb₁ : 1 ≤ b := by linarith
  have h₁ : 10*b^2 ≤ b^8 := by
    rw [show b^8 = b^6*b^2 from pow_add b 6 2]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (10:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hb 6))
      (sq_nonneg b)
  have h₂ : 2*b ≤ b^8 := by
    have h : b ≤ b^2 := by simpa using pow_le_pow_right₀ hb₁ (by decide : 1 ≤ 2)
    linarith
  calc
    _ ≤ n*(5*b+L) := mul_le_mul_of_nonneg_left (by linarith) hn0
    _ ≤ 2*b*(5*b+L) := mul_le_mul_of_nonneg_right hn (by linarith)
    _ = 10*b^2 + 2*b*L := by ring
    _ ≤ b^8 + b^8*L := add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (by linarith))
    _ = _ := by ring

theorem det_budget (B n : ℕ) (L : ℝ) (hB : 0 < B) (hn : n + 1 ≤ 2*B)
    (hl : 1 ≤ L) :
    (n.factorial:ℝ) * ((B:ℝ)*(((B:ℝ)+1)^2 * exp (L-1)))^n ≤
      exp ((B:ℝ)^8*(L+1)) := by
  have ht : ∀ x : ℝ, x ≤ exp (x-1) := fun x => by
    simpa only [sub_add_cancel] using add_one_le_exp (x-1)
  have hf : (n.factorial:ℝ) ≤ exp ((n:ℝ)-1)^n :=
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
      (pow_le_pow_left₀ (by positivity) (ht n) _)
  have hb : (B:ℝ)*(((B:ℝ)+1)^2 * exp (L-1)) ≤
      exp ((B:ℝ)-1)*(exp B ^ 2*exp (L-1)) :=
    mul_le_mul (ht B) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_one_le_exp B) _) (exp_pos _).le)
      (by positivity) (exp_pos _).le
  refine (mul_le_mul hf (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    (by positivity)).trans ?_
  rw [← mul_pow,sq,← exp_add,← exp_add,← exp_add,← exp_add,← exp_nat_mul]
  apply exp_le_exp.mpr
  have hn' : (n:ℝ) + 1 ≤ 2*(B:ℝ) := by exact_mod_cast hn
  by_cases h : B = 1
  · subst B
    push_cast at *
    have h₂ : (n:ℝ) ≤ 1 := by linarith
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ L)]
  · have he := large_budget (b := B) (n := n) (L := L)
      (by exact_mod_cast (by omega : 2 ≤ B)) (by linarith) (by positivity) hl
    linarith only [he]

#print axioms det_budget
end
end Buchi.S2.Singular
