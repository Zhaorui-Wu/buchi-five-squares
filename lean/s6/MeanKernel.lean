import MeanDefs

namespace Buchi.S6.Mean

/-- One-sided Lipschitz estimate on the unit interval. -/
private theorem pow_error {a b e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (he : 0 ≤ e) (h : a ≤ b + e) (k : ℕ) :
    a^k ≤ b^k + k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg ha k)
    have h2 := mul_le_mul_of_nonneg_right ih hb
    have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n := k)) he
    have h4 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (k:ℝ)*e by positivity)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [h1, h2, h3, h4]

/-- Comparison with powers via the descending factorial, including m < k. -/
private theorem choose_lower {n m k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : a * ((n:ℝ)+k) ≤ ((m-k:ℕ):ℝ)) :
    a^k ≤ (m.choose k : ℝ) / ((n+k).choose k : ℝ) := by
  have hd : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n+k)
  have hl : ((m-k:ℕ):ℝ)^k ≤ (m.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : m-k ≤ m+1-k) k).trans
      (m.pow_sub_le_descFactorial k)
  have hu : ((n+k).descFactorial k : ℝ) ≤ ((n:ℝ)+k)^k := by
    exact_mod_cast (n+k).descFactorial_le_pow k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hf
  calc
    _ = a^k * ((n+k).descFactorial k : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring
    _ ≤ a^k * ((n:ℝ) + k)^k := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ ((m-k:ℕ):ℝ)^k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h _
    _ ≤ _ := by rwa [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hl

private theorem choose_upper {n m k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : (m:ℝ) ≤ b * n) :
    (m.choose k : ℝ) / ((n+k).choose k : ℝ) ≤ b^k := by
  have hd : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n+k)
  have hl : (n:ℝ)^k ≤ ((n+k).descFactorial k : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : n ≤ n+k+1-k) k).trans
      ((n+k).pow_sub_le_descFactorial k)
  have hu : (m.descFactorial k : ℝ) ≤ (m:ℝ)^k := by
    exact_mod_cast m.descFactorial_le_pow k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hf
  calc
    _ ≤ (m:ℝ)^k := by rwa [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hu
    _ ≤ (b * (n:ℝ))^k := pow_le_pow_left₀ (by positivity) h _
    _ ≤ b^k * ((n+k).descFactorial k : ℝ) := by rw [mul_pow]; gcongr
    _ = _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring

/-- Apply the two comparisons with clipped endpoints so the power
estimate never needs to leave the unit interval. -/
private theorem choose_error {n m : ℕ} {w e : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 ≤ e) (hm : m ≤ n+42)
    (hl : (w-e) * ((n:ℝ)+42) ≤ ((m-42:ℕ):ℝ))
    (hu : (m:ℝ) ≤ (w+e) * n) :
    |(m.choose 42 : ℝ) / ((n+42).choose 42 : ℝ) - w^42| ≤ 42*e := by
  have hd : 0 < ((n+42).choose 42 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 42 ≤ n+42)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    have hle : (m.choose 42 : ℝ) / ((n+42).choose 42 : ℝ) ≤ min (w+e) 1 ^ 42 := by
      rcases le_total (w+e) 1 with h|h
      · rw [min_eq_left h]
        exact choose_upper (by positivity) hu
      · rw [min_eq_right h, one_pow, div_le_one hd]
        exact_mod_cast Nat.choose_le_choose 42 hm
    have hp := pow_error (by positivity : 0 ≤ min (w+e) 1)
      (min_le_right _ _) hw hw' he (min_le_left _ _) 42
    exact hle.trans (by simpa using hp)
  · rw [sub_le_iff_le_add']
    have hl' : max (w-e) 0 * ((n:ℝ)+(42:ℕ)) ≤ ((m-42:ℕ):ℝ) := by
      rcases le_total (w-e) 0 with h|h
      · rw [max_eq_right h, zero_mul]
        positivity
      · rw [max_eq_left h]
        simpa using hl
    have hp := pow_error hw hw' (le_max_right (w-e) 0)
      (max_le (by linarith) zero_le_one) he (by linarith [le_max_left (w-e) 0]) 42
    have hle := choose_lower (n := n) (m := m) (k := 42) (le_max_right _ _) hl'
    exact (show w^42 ≤ max (w-e) 0 ^ 42 + 42*e by simpa using hp).trans
      (add_le_add hle le_rfl)

private theorem scaled_error {d z : ℝ} {n l : ℕ} (hd : 10^50 ≤ d) (hz : 0 ≤ z)
    (hn : |(n:ℝ) - 43*d| ≤ 1/10^48*d)
    (hl : |(l:ℝ) - z*d| ≤ 42/10^48*d) :
    |((n+42-l).choose 42 : ℝ) / ((n+42).choose 42 : ℝ) -
      max (1-z/43) 0 ^ 42| ≤ 1/10^35 := by
  let w := max (1-z/43) 0
  have hw : 0 ≤ w := le_max_right _ _
  have hw' : w ≤ 1 := max_le (by linarith) zero_le_one
  have hd' : 0 ≤ d := by linarith
  have hn' := abs_le.mp hn
  have hl' := abs_le.mp hl
  have h1 := mul_le_mul_of_nonneg_left hn'.2 hw
  have h2 := mul_le_mul_of_nonneg_left hn'.1 hw
  have h3 := mul_le_mul_of_nonneg_right hw' hd'
  refine (choose_error hw hw' (by norm_num : (0:ℝ) ≤ 1/10^40)
    (Nat.sub_le (n+42) l) ?_ ?_).trans (by norm_num)
  · have hnat : (n:ℝ) ≤ ((n+42-l-42:ℕ):ℝ) + l := by
      exact_mod_cast (show n ≤ n+42-l-42+l by omega)
    rcases le_total (1-z/43) 0 with h|h
    · have hw0 : w = 0 := max_eq_right h
      rw [hw0]
      exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans
        (Nat.cast_nonneg _)
    · have he : w = 1-z/43 := max_eq_left h
      have he' : w*d = (1-z/43)*d := congrArg (fun a : ℝ => a*d) he
      linarith only [hd, hn'.1, hl'.2, h1, h3, he', hw', hnat]
  · rcases le_total (n+42) l with h|h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      positivity
    · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_ofNat]
      have he := mul_le_mul_of_nonneg_right (show 1-z/43 ≤ w from le_max_left _ _) hd'
      linarith only [hd, hn'.1, hn'.2, hl'.1, h2, h3, he]

private theorem weighted {d x : ℝ} {u i : ℕ} (hi : i ≤ 21)
    (hu : |(u:ℝ)+1 - x*d| ≤ 1/10^48*d) :
    |((i*(u+1):ℕ):ℝ) - i*x*d| ≤ 21/10^48*d := by
  push_cast
  rw [mul_assoc (i:ℝ) x d, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  calc
    _ ≤ 21 * (1/10^48*d) :=
      mul_le_mul (by exact_mod_cast hi) hu (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The clipped simplex summand at the two rounded lattice thresholds. -/
theorem kernel_bound {d x y : ℝ} {n u v i j : ℕ} (hd : 10^50 ≤ d)
    (hn : |(n:ℝ) - 43*d| ≤ 1/10^48*d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : |(u:ℝ)+1 - x*d| ≤ 1/10^48*d) (hv : |(v:ℝ)+1 - y*d| ≤ 1/10^48*d)
    (hi : i ≤ 21) (hj : j ≤ 21) :
    |(Nat.choose (n+42-(i*(u+1)+j*(v+1))) 42 : ℝ) / (Nat.choose (n+42) 42 : ℝ) -
      Strips.kernel i j x y| ≤ 1/10^35 := by
  unfold Strips.kernel
  apply scaled_error hd (by positivity) hn
  rw [Nat.cast_add, add_mul, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (weighted hi hu) (weighted hj hv)).trans ?_)
  exact le_of_eq (by ring)

#print axioms kernel_bound
end Buchi.S6.Mean
