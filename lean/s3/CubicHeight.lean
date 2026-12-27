import CubicBounds
import CubicAbc

/-! §3. Return from the nonzero value of a separable binary cubic.
The only external arithmetic hypothesis is the Project 11 public abc
statement. In particular the parameter bound does not assume a bound on
any Sylvester determinant or a supplied small Hessian value. -/

open AbcInequalityRationals.AbcStatement

namespace Buchi.S3.Cubic

variable {A B C E r s T : ℤ} {K L d : ℝ}

def coeffMax (A B C E : ℤ) : ℤ :=
  max 1 (max (max |A| |B|) (max |C| |E|))

theorem parameterBound (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    (hd : disc A B C E ≠ 0) (hj : J A B C E r s ≠ 0) (hT : 1 ≤ T)
    (hA : |A| ≤ T) (hB : |B| ≤ T) (hC : |C| ≤ T) (hE : |E| ≤ T) :
    max |(r : ℝ)| |(s : ℝ)| ≤
      56 * (T : ℝ)^3 * (K^11 * (23328 * (T : ℝ)^4 * |(J A B C E r s : ℝ)|^2)^23) := by
  let m := 432 * disc A B C E * J A B C E r s ^ 2
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hd) (pow_ne_zero _ hj)
  have hm' : |m| ≤ 23328 * T^4 * |J A B C E r s|^2 := by
    unfold m
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℤ) < 432)]
    calc
      _ ≤ 432 * (54 * T^4) * |J A B C E r s|^2 := by
        gcongr
        exact disc_le hA hB hC hE
      _ = _ := by ring
  have hμ : |J A B C E r s| ≤ |m| := by
    have hμ' : J A B C E r s ∣ m :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    exact Int.le_of_dvd (abs_pos.mpr hm) (by simpa using hμ')
  have hq : |(Q A B C E r s : ℝ)| ≤ |((4 * Q A B C E r s : ℤ) : ℝ)| := by
    rw [Int.cast_mul, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  have hp := pair_le hd hj hT hA hB hC hE
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  calc
    _ ≤ 56 * (T : ℝ)^3 * max |(J A B C E r s : ℝ)| |(Q A B C E r s : ℝ)| := by
      exact_mod_cast hp
    _ ≤ 56 * (T : ℝ)^3 * (K^11 * |(m : ℝ)|^23) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine max_le ?_ (hq.trans (abcBound hK abc hm (mordell A B C E r s)))
      have hμ' : |(J A B C E r s : ℝ)| ≤ |(m : ℝ)| := by exact_mod_cast hμ
      exact hμ'.trans ((le_max_right _ _).trans (abcMax hK abc hm (mordell A B C E r s)))
    _ ≤ _ := by gcongr; exact_mod_cast hm'

private theorem logEstimate {U V : ℝ} (hK : 1 ≤ K) (hU : 0 < U) (hV : 0 < V)
    (hd : 128 ≤ d) (hL : 1 ≤ L)
    (h1 : Real.log U ≤ d^48*L) (h2 : Real.log V ≤ d^49*L) :
    Real.log (56 * U^3 * (K^11 * (23328 * U^4 * V^2)^23)) ≤
      11 * Real.log K + d^52*L := by
  have hk : 0 < K := by linarith
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hd' : 1 ≤ d := by linarith
  have h3 : d^48 * L ≤ d^49 * L := by gcongr; norm_num
  have h4 : 1 ≤ d^49 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd') hL
  have h5 : 128^3 * (d^49 * L) ≤ d^52 * L := by
    calc
      _ ≤ d^3 * (d^49 * L) := by gcongr
      _ = _ := by ring
  push_cast
  linarith only [h1, h2, h3, h4, h5,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 56),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23328)]

theorem cubicHeightAt (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    (hd : 128 ≤ d) (hL : 1 ≤ L)
    (hdisc : disc A B C E ≠ 0) (hj : J A B C E r s ≠ 0)
    (h1 : Real.log (coeffMax A B C E : ℝ) ≤ d^48 * L)
    (h2 : Real.log |(J A B C E r s : ℝ)| ≤ d^49 * L) :
    Real.log (max |(r : ℝ)| |(s : ℝ)|) ≤ 11 * Real.log K + d^52 * L := by
  have ht : 1 ≤ coeffMax A B C E := le_max_left _ _
  have ht' : 0 < (coeffMax A B C E : ℝ) := by exact_mod_cast (show 0 < coeffMax A B C E by omega)
  have hμ : 0 < |(J A B C E r s : ℝ)| := by exact_mod_cast abs_pos.mpr hj
  have hr : 0 < max |(r : ℝ)| |(s : ℝ)| := by exact_mod_cast pair_pos hj
  refine (Real.log_le_log hr ?_).trans (logEstimate hK ht' hμ hd hL h1 h2)
  apply parameterBound hK abc hdisc hj ht <;> unfold coeffMax <;> omega

/-- Keep the large integer opaque to arithmetic simplification. -/
noncomputable def K11 : ℝ := (tower 3 210 : ℕ)

theorem K11_ge_one : 1 ≤ K11 := by
  have ht (n x : ℕ) : 1 ≤ tower (n+1) x := by
    rw [tower]
    exact Nat.one_le_two_pow
  unfold K11
  exact_mod_cast ht 2 210

theorem abcAtTen (mit : AbcInequalityRationals.Statement) :
    NaturalInequalityAt (1/11) K11 := by
  have h := mit 10
  rw [show ((10:ℕ):ℝ) + 1 = 11 by norm_num, show 12*10+90 = (210:ℕ) by decide] at h
  exact h

theorem cubicHeight (mit : AbcInequalityRationals.Statement)
    (hd : 128 ≤ d) (hL : 1 ≤ L)
    (hdisc : disc A B C E ≠ 0) (hj : J A B C E r s ≠ 0)
    (h1 : Real.log (coeffMax A B C E : ℝ) ≤ d^48 * L)
    (h2 : Real.log |(J A B C E r s : ℝ)| ≤ d^49 * L) :
    Real.log (max |(r : ℝ)| |(s : ℝ)|) ≤ 11 * Real.log K11 + d^52 * L :=
  cubicHeightAt K11_ge_one (abcAtTen mit) hd hL hdisc hj h1 h2

#print axioms cubicHeight
end Buchi.S3.Cubic
