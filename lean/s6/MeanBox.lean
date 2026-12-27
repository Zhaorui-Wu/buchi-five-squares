import MeanInc
import MeanKernel
import IntegralMean

namespace Buchi.S6.Mean
open Finset Buchi.S6.Strips

private theorem cdf_error {a b : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i ≤ 21, |a i - b i| ≤ ε) :
    |(∑ i ∈ range 22, coeff 21 i * a i) - ∑ i ∈ range 22, coeff 21 i * b i| ≤
      22 * (2^21 * ε) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range 22, 2^21 * ε := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul]
      have hc : |coeff 21 i| ≤ (2:ℝ)^21 := by
        simp only [coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul]
        exact_mod_cast Nat.choose_le_two_pow 21 i
      exact mul_le_mul hc (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- The discrete rectangle probability approximates the continuous CDF
uniformly. Both signed sums are bounded before any cancellation is used. -/
theorem box_bound {d x y : ℝ} {n u v : ℕ}
    (hd : 10^50 ≤ d) (hn : |(n:ℝ) - 43*d| ≤ 1/10^48*d)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : |(u:ℝ)+1 - x*d| ≤ 1/10^48*d)
    (hv : |(v:ℝ)+1 - y*d| ≤ 1/10^48*d) :
    |(boxCount n u v : ℝ) / (Nat.choose (n+42) 42 : ℝ) - jointCDF x y| ≤ 1/10^18 := by
  let f (i j : ℕ) : ℝ :=
    (Nat.choose (n+42-(i*(u+1)+j*(v+1))) 42 : ℝ) / (Nat.choose (n+42) 42 : ℝ)
  have he : (boxCount n u v : ℝ) / (Nat.choose (n+42) 42 : ℝ) =
      ∑ i ∈ range 22, coeff 21 i * ∑ j ∈ range 22, coeff 21 j * f i j := by
    rw [boxCount_eq, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff, f, div_eq_mul_inv, mul_assoc]
  rw [he, jointCDF]
  have h (i : ℕ) (hi : i ≤ 21) :=
    cdf_error (a := f i) (b := fun j => kernel i j x y) (ε := 1/10^35)
      (fun _ hj => kernel_bound hd hn hx hy hu hv hi hj)
  exact (cdf_error h).trans (by norm_num)

#print axioms box_bound
end Buchi.S6.Mean
