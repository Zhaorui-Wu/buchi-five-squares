import ParamPrimitiveCasselsReflect

namespace Buchi.S3.Param.SmallZero

variable {A : Mat} {x y : Vec} {H m : ℤ}

theorem pair_bound (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ i, |x i| ≤ m)
    (hy : ∀ i, |y i| ≤ m) : |pair A x y| ≤ 9*H*m^2 := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hA 0 0)
  have hm : 0 ≤ m := (abs_nonneg _).trans (hx 0)
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, H*m*m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hA i j) (hx i) (abs_nonneg _) hH) (hy j)
        (abs_nonneg _) (mul_nonneg hH hm)
    _ = _ := by simp; ring

theorem reflect_bound (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ i, |x i| ≤ m)
    (hy : ∀ i, |y i| ≤ m) (i : Fin 3) : |reflect A x y i| ≤ 27*H*m^3 := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hA 0 0)
  have hb : |polar A x y| ≤ 9*H*m^2 + 9*H*m^2 :=
    (abs_add_le _ _).trans (add_le_add (pair_bound hA hx hy) (pair_bound hA hy hx))
  unfold reflect mix
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (pair_bound hA hy hy) (hx i) (abs_nonneg _) (by positivity))
    (mul_le_mul hb (hy i) (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem shrink (hA : ∀ i j, |A i j| ≤ H) (hx : ∀ i, |x i| ≤ m)
    (hz : pair A x x = 0) (hm : 0 < m) {N k : ℤ} (hN : 27*H < N^2)
    (he : ∀ i, N*|m*y i - k*x i| < m) (hn : 0 < N)
    (i : Fin 3) : |reflect A x y i| < m := by
  let e := mix m k y x
  have hy (i) : |mix N 0 e x i| ≤ m := by
    rw [mix,zero_mul,sub_zero,abs_mul,abs_of_pos hn]
    exact (he i).le
  have h := reflect_bound hA hx hy i
  rw [← reflect_scale hz N 0 i] at h
  unfold e at h
  rw [← reflect_scale hz m k i, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)] at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg N)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
  calc
    _ = N^2 * (m^2 * |reflect A x y i|) := by ring
    _ ≤ 27*H*m^3 := h
    _ < N^2*m^3 := mul_lt_mul_of_pos_right hN (by positivity)
    _ = _ := by ring

end Buchi.S3.Param.SmallZero
