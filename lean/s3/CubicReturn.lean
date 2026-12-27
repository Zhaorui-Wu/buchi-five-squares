import CubicHeight

namespace Buchi.S3.Cubic

variable {A B C E r s Z W : ℤ} {a : ℕ} {d L : ℝ}

/-- For a cubic it suffices that J have no rational projective root.
If the discriminant vanishes, the first pair below gives a root unless
both coordinates vanish, in which case the second pair does. -/
theorem disc_ne (h : ∀ x y, J A B C E x y = 0 → x = 0 ∧ y = 0) :
    disc A B C E ≠ 0 := by
  intro hd
  have h1 : J A B C E (9*A*E-B*C) (2*(B^2-3*A*C)) = 0 := by
    rw [show J A B C E (9*A*E-B*C) (2*(B^2-3*A*C)) =
          -(27*A^2*E-9*A*B*C+2*B^3) * disc A B C E by unfold J disc; ring,
        hd, mul_zero]
  obtain ⟨hr, hs⟩ := h _ _ h1
  have h2 : J A B C E (-B) (3*A) = 0 := by
    unfold J
    linear_combination 3*A^2 * hr + A*B * hs
  have ha : A = 0 := by have := (h _ _ h2).2; omega
  have := (h 1 0 (by simp [J, ha])).1
  exact one_ne_zero this

/-- The binary form N of degree a is represented by its a+1 coefficients.
At the given integral point W is the value of the denominator form. -/
theorem projectionHeight (N : ℕ → ℤ) (ha : (a : ℝ) ≤ d)
    (hZ : 0 < Z) (hW : W ≠ 0) (hrs : 0 < max |r| |s|)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp (d^47 * L)) :
    Real.log Z ≤ d * Real.log (max |(r : ℝ)| |(s : ℝ)|) + d^47*L + Real.log (d+1) := by
  let H := max |(r : ℝ)| |(s : ℝ)|
  have hH : 1 ≤ H := by
    unfold H
    exact_mod_cast (show 1 ≤ max |r| |s| by omega)
  have hH' : 0 < H := by linarith
  have h0 : (0:ℝ) < Z := by exact_mod_cast hZ
  have h1 : 1 ≤ |(W : ℝ)| := by
    exact_mod_cast (show 1 ≤ |W| from Int.add_one_le_of_lt (abs_pos.mpr hW))
  have h2 : (Z : ℝ) * W = ∑ i ∈ Finset.range (a+1), (N i : ℝ) * (r : ℝ)^i * (s : ℝ)^(a-i) :=
    by exact_mod_cast hz
  have h3 : 0 < d+1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb : (Z : ℝ) ≤ (d+1) * (Real.exp (d^47*L) * H^a) := by
    calc
      _ ≤ (Z : ℝ) * |(W : ℝ)| := le_mul_of_one_le_right h0.le h1
      _ = |(Z : ℝ) * W| := by rw [abs_mul, abs_of_pos h0]
      _ ≤ ∑ _i ∈ Finset.range (a+1), Real.exp (d^47*L) * H^a := by
        rw [h2]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i hi
        have hi' : i ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        calc
          _ ≤ Real.exp (d^47*L) * H^i * H^(a-i) := by
            gcongr
            · exact hn i hi'
            · exact le_max_left _ _
            · exact le_max_right _ _
          _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi']
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        gcongr
  apply (Real.log_le_log h0 hb).trans
  rw [Real.log_mul h3.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow]
  have h4 := mul_le_mul_of_nonneg_right ha (Real.log_nonneg hH)
  change _ ≤ d * Real.log H + d^47 * L + Real.log (d+1)
  linarith

private theorem returnEstimate {h t k : ℝ} (hd : 128 ≤ d) (hL : 1 ≤ L) (hk : 0 ≤ k)
    (hz : h ≤ d * t + d^47 * L + Real.log (d+1)) (ht : t ≤ 11 * k + d^52 * L) :
    h ≤ d^54 * L + 12*d*k := by
  have hd' : 1 ≤ d := by linarith
  have h1 : d^47 * L ≤ d^53 * L := by gcongr; norm_num
  have h2 : d ≤ d^53 * L :=
    (le_self_pow₀ hd' (by decide)).trans (le_mul_of_one_le_right (by positivity) hL)
  have h3 : 3 * (d^53 * L) ≤ d^54 * L := by
    calc
      _ ≤ d * (d^53 * L) := by gcongr; linarith
      _ = _ := by ring
  have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < d+1)
  linarith only [hz, mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ d),
    h1, h2, h3, h4, mul_nonneg (by linarith : 0 ≤ d) hk]

theorem cubicReturn (mit : AbcInequalityRationals.Statement) (N : ℕ → ℤ)
    (hd : 128 ≤ d) (hL : 1 ≤ L)
    (hdisc : disc A B C E ≠ 0) (hj : J A B C E r s ≠ 0)
    (h1 : Real.log (coeffMax A B C E : ℝ) ≤ d^48 * L)
    (h2 : Real.log |(J A B C E r s : ℝ)| ≤ d^49 * L)
    (ha : (a : ℝ) ≤ d) (hZ : 0 < Z) (hW : W ≠ 0)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp (d^47 * L)) :
    Real.log Z ≤ d^54 * L + 12*d*Real.log K11 :=
  returnEstimate hd hL (Real.log_nonneg K11_ge_one)
    (projectionHeight N ha hZ hW (pair_pos hj) hz hn)
    (cubicHeight mit hd hL hdisc hj h1 h2)

#print axioms cubicReturn
#print axioms disc_ne
end Buchi.S3.Cubic
