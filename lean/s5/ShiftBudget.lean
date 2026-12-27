import MordellReturnWindow
import RootWeight
import ProjectionCaps
import DivisorOrder

open Buchi.S4.Window Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06
namespace Buchi.S5

variable {H : ℕ} {Y : Roots}
local notation "D" => degreeCap

/-- Only short dyadic exponents are evaluated. The lower bound for log H
and the full denominator of c remain symbolic. -/
private theorem log_floor (hH : tower 216 ≤ H) : dy 250 ≤ Real.log H :=
  (dy_mono (by decide : 250 ≤ 2^216-1)).trans (log_window hH)

private theorem log_small {n : ℕ} (hn : n ≤ 2^250) (hH : tower 216 ≤ H) :
    (n : ℝ) ≤ Real.log H := by
  apply le_trans _ (log_floor hH)
  unfold dy
  exact_mod_cast hn

theorem log_divisor_order (hH : tower 216 ≤ H) :
    12 * (divisorOrder : ℝ) ≤ Real.log H := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    log_small (n := 12*divisorOrder) (by decide +kernel) hH

theorem log_twelve (hH : tower 216 ≤ H) : 12 ≤ Real.log H := by
  simpa only [Nat.cast_ofNat] using log_small (n := 12) (by decide) hH

/-- Retain an additional factor of two after paying the reciprocal of c. -/
private theorem margin_floor (hH : tower 216 ≤ H) :
    dy 250 < 2 * (invC : ℝ)⁻¹ * Real.log H := by
  have hinv : (invC : ℝ) = dy C := by
    rw [invC_eq, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hp : 0 < (invC : ℝ) := Nat.cast_pos.mpr invC_pos
  have he : dy 250 ≤ (invC : ℝ)⁻¹ * Real.log H := by
    rw [le_inv_mul_iff₀ hp, hinv, dy_mul]
    exact (dy_mono (by decide : C + 250 ≤ 2^216 - 1)).trans (log_window hH)
  rw [mul_assoc]
  exact lt_of_lt_of_le (show dy 250 < 2 * dy 250 by linarith only [dy_pos 250])
    (mul_le_mul_of_nonneg_left he (by norm_num))

private theorem log_grid (n : ℕ) :
    Real.log (((2*n+1 : ℕ) : ℝ)^(2*n+2) * (n+1:ℝ)) ≤
      (((2*n+2)*(2*n+1)+(n+1) : ℕ) : ℝ) := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add _ (n+1),
    Nat.cast_mul (2*n+2), Nat.cast_add n 1, Nat.cast_one]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
    (Real.log_le_self (by positivity))

theorem hmargin (hH : tower 216 ≤ H) :
    ((2*D+1 : ℕ) : ℝ)^(2*D+2) * (D+1:ℝ) <
      Real.exp (2 * (invC : ℝ)⁻¹ * Real.log H) := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).mp
  refine (log_grid D).trans_lt (lt_of_le_of_lt ?_ (margin_floor hH))
  unfold dy
  exact_mod_cast (show (2*D+2)*(2*D+1)+(D+1) ≤ 2^250 by decide +kernel)

private theorem exp_gap {h : ℝ} (hh : 72 ≤ h) : 8 * Real.exp (8*h/9) < Real.exp h := by
  have h₈ : 8 < Real.exp (h/9) :=
    lt_of_lt_of_le (by linarith only [hh]) (Real.add_one_le_exp (h/9))
  calc
    _ < Real.exp (h/9) * Real.exp (8*h/9) :=
      mul_lt_mul_of_pos_right h₈ (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add, show h/9 + 8*h/9 = h by ring]

private theorem shift_height (i : ℕ) (hi : 1 ≤ i) (hmax : i ≤ 24*M) :
    intLogHeight (i:ℤ) ≤ 16*(M₁:ℝ) - 2 := by
  have hlo : (1:ℝ) ≤ i := by exact_mod_cast hi
  rw [intLogHeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right hlo]
  refine (Real.log_le_self (Nat.cast_nonneg _)).trans (le_sub_iff_add_le.mpr ?_)
  exact_mod_cast (Nat.add_le_add_right hmax 2).trans
    (show 24*M+2 ≤ 16*M₁ by decide +kernel)

/-- Every candidate in the interpolation range is large enough as a
divisor, while both the shifted label and the shift itself stay small. -/
theorem shift_budget (hY : RootBounds Y H) (hT : T Y ≠ 4) (hH : tower 216 ≤ H)
    (i : ℕ) (hi : 1 ≤ i) (hmax : i ≤ 24*M) :
    Real.exp (8*Real.log H/9) < ((T Y-(i:ℤ):ℤ) : ℝ) ∧
    intLogHeight (T Y-(i:ℤ)) ≤ 2*Real.log H ∧
    intLogHeight (i:ℤ) ≤ 16*(M₁:ℝ) - 2 := by
  have hp : (0 : ℝ) < H := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hY.large)
  have hh : 72 ≤ Real.log H := by
    simpa only [Nat.cast_ofNat] using log_small (n := 72) (by decide) hH
  have hex := exp_gap hh
  rw [Real.exp_log hp] at hex
  have hit : 8*(i:ℝ) ≤ Real.log H := by
    have hi' : 8*i ≤ 2^250 :=
      (Nat.mul_le_mul_left 8 hmax).trans (show 8*(24*M) ≤ 2^250 by decide +kernel)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using log_small hi' hH
  have ht : (H:ℝ) ≤ 4*(T Y : ℝ) := by exact_mod_cast hY.T_lower hT
  have hsize : Real.exp (8*Real.log H/9) < ((T Y-(i:ℤ):ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast]
    linarith only [hex, ht, hit, Real.log_le_self hp.le]
  refine ⟨hsize, le_trans ?_ hY.T_height, shift_height i hi hmax⟩
  unfold intLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  rw [abs_of_pos ((Real.exp_pos _).trans hsize), Int.cast_sub, Int.cast_natCast]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_abs_self _)

#print axioms shift_budget
#print axioms hmargin
#print axioms log_divisor_order
#print axioms log_twelve

end Buchi.S5
