import MordellReturnWindow
import ComponentBound

open Buchi.S4.Window Buchi.S10
namespace Buchi.S5

/-- Passing from an integral kernel bound to the coefficient budget.  The
estimate uses only the unconditional upper bounds on rows and columns. -/
theorem shift_kernel_bound (n d r s B : ℕ) (z : ℝ)
    (hn : 0 < n) (hs : 0 < s) (hz : 0 ≤ z)
    (ha : r*(s+d*n) ≤ B^4) (hb : r ≤ B^4) :
    ((s : ℝ) * max ((n : ℝ)^d) (Real.exp z)) ^ r ≤
      Real.exp ((B : ℝ)^4 * (1+z)) := by
  have hm : Real.log (max ((n : ℝ)^d) (Real.exp z)) ≤ (d : ℝ)*n+z := by
    rcases le_total ((n : ℝ)^d) (Real.exp z) with h|h
    · rw [max_eq_right h, Real.log_exp]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h, Real.log_pow]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n))
        (Nat.cast_nonneg d)).trans (le_add_of_nonneg_right hz)
  have hA : (r : ℝ)*(s+d*n : ℝ) ≤ (B : ℝ)^4 := by exact_mod_cast ha
  have hB : (r : ℝ) ≤ (B : ℝ)^4 := by exact_mod_cast hb
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (Real.log_le_self (Nat.cast_nonneg s)) hm) (Nat.cast_nonneg r)).trans ?_
  rw [← add_assoc, mul_add, mul_add ((B : ℝ)^4), mul_one]
  exact add_le_add hA (mul_le_mul_of_nonneg_right hB hz)

local notation "N₅" => (24*M : ℕ)
local notation "D₅" => (4*M : ℕ)
local notation "E₅" => (D₅-2*degreeCap : ℕ)
local notation "R₅" => (N₅*(D₅+1) : ℕ)
local notation "S₅" => ((D₅+1)*(D₅+1)+N₅*(E₅+1) : ℕ)

/-- Each of the shifts contributes D₅+1 equations and E₅+1 unknowns;
the common rectangular polynomial supplies the remaining columns. -/
theorem shift_dimensions : 0 < R₅ ∧ R₅ < S₅ := by decide +kernel

theorem shift_kernel_height (z : ℝ) (hz : 0 ≤ z) :
    ((S₅ : ℝ) * max ((N₅ : ℝ)^D₅) (Real.exp z)) ^ R₅ ≤
      Real.exp (((2 : ℝ)^194)^4 * (1+z)) := by
  have h := shift_kernel_bound N₅ D₅ R₅ S₅ (2^194) z
    (by decide +kernel) (by decide +kernel) hz (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

#print axioms shift_dimensions
#print axioms shift_kernel_height
end Buchi.S5
