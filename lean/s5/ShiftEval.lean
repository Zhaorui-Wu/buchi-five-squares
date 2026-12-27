import ShiftLcm
import RootWeight
import MordellReturnWindow

/-! §5.1. Evaluation height for the rectangular interpolation space.
Two separate degree caps of 4M suffice for the height return. -/

open Buchi.S11.Source06 (intLogHeight)
open Buchi.S4.Window
namespace Buchi.S5

def shiftEval {d : ℕ} (Q : Fin (d+1) → Fin (d+1) → ℤ) (x y : ℤ) : ℤ :=
  ∑ a, ∑ b, Q a b * x^a.val * y^b.val

private theorem power_bound {h : ℝ} {d : ℕ} {x : ℤ}
    (hh : 0 ≤ h) (hx : intLogHeight x ≤ 2*h) (a : Fin (d+1)) :
    |(x:ℝ)|^a.val ≤ Real.exp (d*(2*h)) := by
  rw [Real.exp_nat_mul]
  have h1 : |(x:ℝ)| ≤ Real.exp (2*h) :=
    (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans
    (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.le_of_lt_succ a.isLt))

theorem shift_eval_height {d : ℕ} {h l : ℝ} {x y : ℤ}
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hx : intLogHeight x ≤ 2*h) (hy : intLogHeight y ≤ 2*h)
    (Q : Fin (d+1) → Fin (d+1) → ℤ)
    (hq : ∀ a b, |(Q a b : ℝ)| ≤ Real.exp l) :
    intLogHeight (shiftEval Q x y) ≤ 4*d*h + l + 2*Real.log (d+1) := by
  have h1 : |(shiftEval Q x y : ℝ)| ≤
      (d+1:ℝ)^2 * Real.exp (4*d*h+l) := by
    unfold shiftEval
    push_cast
    calc
      _ ≤ ∑ _a : Fin (d+1), ∑ _b : Fin (d+1), Real.exp l *
          Real.exp (d*(2*h)) * Real.exp (d*(2*h)) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        exact mul_le_mul (mul_le_mul (hq a b) (power_bound hh hx a)
          (by positivity) (by positivity)) (power_bound hh hy b) (by positivity) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, ← Real.exp_add, ← Real.exp_add,
          show l + d * (2*h) + d * (2*h) = 4*d*h + l by ring]
        push_cast
        ring
  have h2 : (1:ℝ) ≤ (d+1:ℝ)^2 * Real.exp (4*d*h+l) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (Real.one_le_exp (by positivity))
  unfold intLogHeight
  apply (Real.log_le_log (by positivity) (max_le h2 h1)).trans_eq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  push_cast
  ring

private theorem coeff_budget {h : ℝ} (hh : dy (2^216-1) ≤ h) :
    dy 194 ^ 4 * (1 + 4*c*h) ≤ 2*h := by
  have hh' := (dy_pos _).le.trans hh
  have hc : 0 < c := inv_pos.mpr (dy_pos C)
  have hd : dy (K+780) ≤ h := (dy_mono (by unfold K; decide)).trans hh
  have hl : dy 194 ^ 4 * (1 + 4*c*h) ≤ L h := by
    unfold L
    linarith only [show 0 ≤ (16*(M:ℝ))^3 by positivity,
      show 0 ≤ dy 194 ^ 4 * (1 + 4*c*h) by positivity]
  have hk : 1 ≤ dy K := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hl' : 0 ≤ L h := zero_le_one.trans (lambda_one hh')
  have hp := (le_mul_of_one_le_left hl' hk).trans (coefficient_part h)
  linarith only [hh', hd, hl, hp]

private theorem log_loss {h : ℝ} (hh : dy (2^216-1) ≤ h) :
    ((24*M).choose 2 : ℝ) * Real.log ((24*M:ℕ):ℝ) ≤ h := by
  have hp : 0 < ((24*M:ℕ):ℝ) := by exact_mod_cast (by decide : 0 < 24*M)
  calc
    _ ≤ ((24*M).choose 2 : ℝ) * ((24*M:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
    _ ≤ dy 780 := by
      unfold dy
      rw [Nat.choose_two_right]
      exact_mod_cast (by decide +kernel : 24*M*(24*M-1)/2 * (24*M) ≤ (2:ℕ)^780)
    _ ≤ _ := (dy_mono (by decide : 780 ≤ 2^216-1)).trans hh

theorem shift_eval_margin {h : ℝ} (hh : dy (2^216-1) ≤ h) :
    4*((4*M:ℕ):ℝ)*h + dy 194 ^ 4 * (1 + 4*c*h) + 2*Real.log (((4*M:ℕ):ℝ)+1) <
    (8/9)*((24*M:ℕ):ℝ)*h - ((24*M).choose 2 : ℝ) * Real.log ((24*M:ℕ):ℝ) := by
  have hc : 2*Real.log (((4*M:ℕ):ℝ)+1) ≤ h := by
    have h1 : 2*((4*M:ℕ):ℝ) ≤ dy 780 := by
      unfold dy
      exact_mod_cast (by decide +kernel : 2*(4*M) ≤ (2:ℕ)^780)
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((4*M:ℕ):ℝ)+1)
    linarith only [h1, h2, (dy_mono (by decide : 780 ≤ 2^216-1)).trans hh]
  have hm : (1:ℝ) ≤ M := by norm_num [M]
  have hp := (dy_pos _).trans_le hh
  have hh' := le_mul_of_one_le_left hp.le hm
  have hl := log_loss hh
  push_cast at hc hl ⊢
  linarith only [hc, hl, hp, hh', coeff_budget hh]

theorem shift_eval_zero {Y : Roots} {H : ℕ} (hH : tower 216 ≤ H) (hY : RootBounds Y H)
    (Q : Fin (4*M+1) → Fin (4*M+1) → ℤ)
    (hq : ∀ a b, |(Q a b : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1 + 4*c*Real.log H)))
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ 24*M → Real.exp (8*Real.log H/9) < (T Y:ℝ) - i)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 24*M → T Y - (i:ℤ) ∣ shiftEval Q (T Y) (S Y)) :
    shiftEval Q (T Y) (S Y) = 0 := by
  have hc : 0 < c := inv_pos.mpr (dy_pos C)
  have hh := hY.log_pos.le
  apply shift_zero (by decide : 0 < 24*M) hd hb
  refine lt_of_le_of_lt ?_ (shift_eval_margin (log_window hH))
  exact shift_eval_height hh (by positivity) hY.T_height hY.S_height Q hq

#print axioms shift_eval_zero
end Buchi.S5
