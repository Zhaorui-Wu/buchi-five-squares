import ParamPrimitiveLaurent

open HahnSeries
open scoped Polynomial
open Polynomial (aeval aeval_eq_sum_range)
noncomputable section
namespace Buchi.S3.Param

variable {k : Type*} [Field k]
local notation "L" => LaurentSeries k

theorem regular_mul {x y : L} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases hy.eq_or_lt with h|h
  · simpa only [← h] using coeff_mul_regular hx y
  rw [coeff_eq_zero_of_lt_order h, mul_zero]
  by_cases hn : x = 0
  · rw [hn,zero_mul,coeff_zero]
  have hm : y ≠ 0 := by intro he; rw [he,order_zero] at h; exact lt_irrefl _ h
  exact coeff_eq_zero_of_lt_order (by rw [order_mul hn hm]; exact add_pos_of_nonneg_of_pos hx h)

theorem regular_mul_eval {x t : L} (hx : 0 ≤ x.order) (ht : 0 ≤ t.order) (P : k[X]) :
    (x*aeval t P).coeff 0 = x.coeff 0 * aeval (t.coeff 0) P := by
  have ho (i : ℕ) : 0 ≤ (t^i).order := by
    rw [order_pow,nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) ht
  have hp (i : ℕ) : (t^i).coeff 0 = t.coeff 0 ^ i := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ, regular_mul (ho i) ht, hi, pow_succ]
  rw [aeval_eq_sum_range, Finset.mul_sum, coeff_sum, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst (c : k) : algebraMap k L c = single (0:ℤ) c := by
    rw [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_eq,ofPowerSeries_C]
    rfl
  rw [Algebra.smul_def, hconst, mul_left_comm, coeff_single_zero_mul, regular_mul hx (ho i),
    hp, smul_eq_mul, mul_left_comm]

theorem regular_value {t x : L} (ht : 0 ≤ t.order) (hx : 0 ≤ x.order)
    {w u : k[X]} (he : x * aeval t w = aeval t u) :
    x.coeff 0 * aeval (t.coeff 0) w = aeval (t.coeff 0) u := by
  have h := regular_mul_eval (x := (1:L)) (by simp) ht u
  rw [← regular_mul_eval hx ht, he]
  simpa using h

end Buchi.S3.Param
