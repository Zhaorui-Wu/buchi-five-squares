import CubicForms

namespace Buchi.S3.Cubic

variable {A B C E r s T H : ℤ}

private lemma tri (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

theorem disc_le (hA : |A| ≤ T) (hB : |B| ≤ T) (hC : |C| ≤ T) (hE : |E| ≤ T) :
    |disc A B C E| ≤ 54 * T^4 := by
  have hT := (abs_nonneg A).trans hA
  unfold disc
  calc
    _ ≤ |B^2*C^2| + |4*A*C^3| + |4*B^3*E| + |27*A^2*E^2| + |18*A*B*C*E| :=
      (abs_add_le _ _).trans (add_le_add
        ((tri _ _).trans (add_le_add
          ((tri _ _).trans (add_le_add (tri _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ T^2*T^2 + 4*T*T^3 + 4*T^3*T + 27*T^2*T^2 + 18*T*T*T*T := by
      simp only [abs_mul, abs_pow]
      gcongr <;> norm_num
    _ = _ := by ring

theorem lin_le (hA : |A| ≤ T) (hB : |B| ≤ T) (hC : |C| ≤ T) (hE : |E| ≤ T)
    (hr : |r| ≤ H) (hs : |s| ≤ H) : |lin A B C E r s| ≤ 46*T^3*H := by
  have hT := (abs_nonneg A).trans hA
  have hH := (abs_nonneg r).trans hr
  unfold lin
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ (|6*B*C*E| + |27*A*E^2| + |C^3|) * |r| + |3| * |E| * (|C^2| + |3*B*E|) * |s| := by
      gcongr
      · exact (tri _ _).trans (add_le_add (tri _ _) le_rfl)
      · exact tri _ _
    _ ≤ (6*T*T*T + 27*T*T^2 + T^3)*H + 3*T*(T^2 + 3*T*T)*H := by
      simp only [abs_mul, abs_pow]
      gcongr <;> norm_num
    _ = _ := by ring

theorem quad_le (hB : |B| ≤ T) (hC : |C| ≤ T) (hE : |E| ≤ T)
    (hr : |r| ≤ H) (hs : |s| ≤ H) : |quad B C E r s| ≤ 10*T^2*H^2 := by
  have hT := (abs_nonneg B).trans hB
  have hH := (abs_nonneg r).trans hr
  unfold quad
  refine ((tri _ _).trans (add_le_add (tri _ _) le_rfl)).trans ?_
  simp only [abs_mul, abs_pow]
  have h : |C^2 - 4*B*E| ≤ T^2 + 4*T*T := by
    refine (tri _ _).trans ?_
    simp only [abs_mul, abs_pow]
    gcongr
    norm_num
  calc
    _ ≤ (T^2 + 4*T*T)*H^2 + 2*T*T*H*H + 3*T^2*H^2 := by gcongr <;> norm_num
    _ = _ := by ring

theorem pair_pos (hj : J A B C E r s ≠ 0) : 0 < max |r| |s| := by
  by_contra! hz
  have hr : r = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hz)
  have hs : s = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hz)
  simp [J, hr, hs] at hj

private theorem coord {x d j q l z : ℤ}
    (hd : d ≠ 0) (hT : 1 ≤ T) (hH : 1 ≤ H)
    (id : d*x^4 = l*j + z*q)
    (hl : |l| ≤ 46*T^3*H) (hz : |z| ≤ 10*T^2*H^2) :
    |x|^4 ≤ 56*T^3 * max |j| |q| * H^2 := by
  have hd' : 1 ≤ |d| := Int.add_one_le_of_lt (abs_pos.mpr hd)
  have ht : T^2 ≤ T^3 := pow_le_pow_right₀ hT (by decide)
  have hh : H ≤ H^2 := le_self_pow₀ hH (by decide)
  calc
    _ ≤ |d| * |x|^4 := le_mul_of_one_le_left (by positivity) hd'
    _ = |l*j + z*q| := by rw [← abs_pow, ← abs_mul, id]
    _ ≤ |l*j| + |z*q| := abs_add_le _ _
    _ ≤ 46*T^3*H * |j| + 10*T^2*H^2 * |q| := by rw [abs_mul, abs_mul]; gcongr
    _ ≤ 46*T^3*H^2 * max |j| |q| + 10*T^3*H^2 * max |j| |q| := by
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = _ := by ring

/-- The projective parameter bound requires no coprimality of r,s. -/
theorem pair_le (hd : disc A B C E ≠ 0) (hj : J A B C E r s ≠ 0) (hT : 1 ≤ T)
    (hA : |A| ≤ T) (hB : |B| ≤ T) (hC : |C| ≤ T) (hE : |E| ≤ T) :
    max |r| |s| ≤ 56*T^3 * max |J A B C E r s| |Q A B C E r s| := by
  have hH : 1 ≤ max |r| |s| := Int.add_one_le_of_lt (pair_pos hj)
  have hr := le_max_left |r| |s|
  have hs := le_max_right |r| |s|
  refine (le_self_pow₀ hH (by decide : (2:ℕ) ≠ 0)).trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos (pair_pos hj) 2)
  rw [← pow_add]
  rcases le_total |r| |s| with h | h
  · nth_rw 1 [max_eq_right h]
    exact coord hd hT hH (bezout_swap A B C E r s)
      (lin_le hE hC hB hA hs hr) (quad_le hC hB hA hs hr)
  · nth_rw 1 [max_eq_left h]
    exact coord hd hT hH (bezout A B C E r s)
      (lin_le hA hB hC hE hr hs) (quad_le hB hC hE hr hs)

#print axioms pair_le
end Buchi.S3.Cubic
