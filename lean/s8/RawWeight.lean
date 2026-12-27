import Mathlib.Data.Finsupp.Weight
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Buchi.S8

/-- AAC11 DepRestrictSupport.lean: asIdealEqP for ω=1 and constant depth 22,
with j v = v.val.2. Works for an arbitrary coordinate type. -/
theorem rawWeight {σ : Type} (j : σ → ℕ) (p : ℕ) (hp : 0 < p) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (1 : ℝ) * ((p : ℝ)^(j v+1) / (p : ℝ)^22)) a * (p : ℝ)^21 =
      (Finsupp.weight (fun v => p^(j v)) a : ℕ) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, one_mul,
    Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  field_simp
  norm_cast

theorem weightBound {σ : Type} (j : σ → ℕ) (p : ℕ) (hp : 0 < p)
    (a : σ →₀ ℕ) (d : ℕ) :
    Finsupp.weight (fun v => (1 : ℝ) * ((p : ℝ)^(j v+1) / (p : ℝ)^22)) a ≤ (d : ℝ) ↔
    Finsupp.weight (fun v => p^(j v)) a ≤ d * p^21 := by
  have pos : 0 < (p : ℝ)^21 := pow_pos (by exact_mod_cast hp) _
  rw [← mul_le_mul_iff_left₀ pos, rawWeight j p hp a]
  norm_cast

#print axioms weightBound
end Buchi.S8
