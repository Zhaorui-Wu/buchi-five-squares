import ParamNormalize

/-! Read the value of a regular germ from a rational function whose
parameter has a pole, without needing a normalization of the leading term. -/

open HahnSeries
open scoped Polynomial
open Polynomial (aeval aeval_eq_sum_range')
noncomputable section
namespace Buchi.S3.Param

variable {k : Type*} [Field k]
local notation "L" => LaurentSeries k

theorem coeff_mul_regular {x : L} (hx : 0 ≤ x.order) (y : L) :
    (x * y).coeff y.order = x.coeff 0 * y.coeff y.order := by
  rcases hx.eq_or_lt with h|h
  · simpa only [HahnSeries.leadingCoeff_eq, ← h, zero_add] using coeff_mul_order_add_order x y
  rw [coeff_eq_zero_of_lt_order h, zero_mul]
  by_cases hy : y = 0
  · rw [hy,mul_zero,coeff_zero]
  have hn : x ≠ 0 := by intro he; rw [he, order_zero] at h; exact lt_irrefl _ h
  apply coeff_eq_zero_of_lt_order
  rw [order_mul hn hy]
  exact lt_add_of_pos_left _ h

theorem pole_coefficient {t : L} (ht : t.order < 0) {a : ℕ} {P : k[X]} (hp : P.natDegree ≤ a) :
    (aeval t P).coeff ((a:ℤ)*t.order) = P.coeff a * (t^a).coeff ((a:ℤ)*t.order) := by
  have hconst (c : k) : algebraMap k L c = single (0:ℤ) c := by
    rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_eq,ofPowerSeries_C]
    rfl
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), coeff_sum,
    Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Algebra.smul_def, hconst, coeff_single_zero_mul]
  intro i hi hne
  have hlt : (i:ℤ) < a := by have := Finset.mem_range.mp hi; omega
  rw [Algebra.smul_def, hconst, coeff_single_zero_mul, coeff_eq_zero_of_lt_order, mul_zero]
  rw [order_pow,nsmul_eq_mul]
  exact mul_lt_mul_of_neg_right hlt ht

theorem pole_value {t x : L} (ht : t.order < 0) (hx : 0 ≤ x.order)
    {w u : k[X]} (hw : w ≠ 0) (hu : u.natDegree ≤ w.natDegree)
    (he : x * aeval t w = aeval t u) :
    x.coeff 0 * w.coeff w.natDegree = u.coeff w.natDegree := by
  have h := coeff_mul_regular hx (aeval t w)
  rw [he, param_aeval_order ht hw, pole_coefficient ht hu, pole_coefficient ht le_rfl,
    ← mul_assoc] at h
  have ht' : t ≠ 0 := by intro h; rw [h, order_zero] at ht; exact lt_irrefl _ ht
  apply mul_right_cancel₀ _ h.symm
  rw [← nsmul_eq_mul, ← order_pow]
  exact mt coeff_order_eq_zero.mp (pow_ne_zero _ ht')

end Buchi.S3.Param
