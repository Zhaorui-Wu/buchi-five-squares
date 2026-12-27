import Strips
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §6: integrate the positive-part powers exactly, including the clipping point. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Strips

theorem hasDerivAt_posPow (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun t => max t 0 ^ (n+1)) ((n+1 : ℝ) * max x 0 ^ n) x := by
  have hlo (hx : x ≤ 0) : HasDerivWithinAt (fun t => max t 0 ^ (n+1))
      ((n+1 : ℝ) * max x 0 ^ n) (Iic 0) x := by
    rw [max_eq_right hx, zero_pow hn.ne', mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ hx
    intro t ht
    simp [max_eq_right (show t ≤ 0 from ht)]
  have hhi (hx : 0 ≤ x) : HasDerivWithinAt (fun t => max t 0 ^ (n+1))
      ((n+1 : ℝ) * max x 0 ^ n) (Ici 0) x := by
    rw [max_eq_left hx]
    have hd : HasDerivAt (fun t : ℝ => t ^ (n+1)) ((n+1 : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n+1) x
    apply hd.hasDerivWithinAt.congr_of_mem _ hx
    intro t ht
    rw [max_eq_left (show 0 ≤ t from ht)]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact (hlo hx.le).hasDerivAt (Iic_mem_nhds hx)
  · have hd := (hlo hx.le).union (hhi hx.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hd
  · exact (hhi hx.le).hasDerivAt (Ici_mem_nhds hx)

def P (n : ℕ) (t : ℝ) : ℝ := max (43 * (U : ℝ) - t) 0 ^ n

theorem continuous_P (n : ℕ) : Continuous (P n) :=
  ((continuous_const.sub continuous_id').max continuous_const).pow n

theorem integral_P (n : ℕ) (hn : 0 < n) (a b c : ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, HasDerivAt g c t) :
    ((n+1 : ℝ) * c) * (∫ t in a..b, P n (g t)) = P (n+1) (g a) - P (n+1) (g b) := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun s => P (n+1) (g s))
      (-((n+1 : ℝ) * c) * P n (g t)) t := by
    have h := (hasDerivAt_posPow n hn (43 * U - g t)).comp t ((hg t).const_sub (43 * (U : ℝ)))
    apply h.congr_deriv
    unfold P
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => P (n+1) (g s)) (f' := fun t => -((n+1 : ℝ) * c) * P n (g t))
    (fun t _ => hd t) ((continuous_const.mul ((continuous_P n).comp hc)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, neg_mul] at h
  exact neg_injective (by rw [h, neg_sub])

theorem P_cast (n r : ℕ) : (((43*U-r)^n : ℕ) : ℝ) = P n r := by
  unfold P
  rw [Nat.cast_pow]
  rcases le_total r (43*U) with h | h
  · have hr : (r : ℝ) ≤ 43 * U := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr hr)]
    push_cast
    rfl
  · have hr : 43 * (U : ℝ) ≤ r := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr hr)]

theorem signed_secant (h r s m : ℕ) (hh : 0 < h) (hne : r ≠ s)
    (hm : m ≤ 147) (hs : max r s - min r s = h * m) :
    (line h r s : ℝ) * ((s : ℝ) - r) = (P 44 r - P 44 s) * R * h := by
  have hl : min r s ≤ max r s := (min_le_left ..).trans (le_max_left ..)
  have hp := Nat.pow_le_pow_left (Nat.sub_le_sub_left hl (43*U)) 44
  have he := congrArg (fun k : ℕ => (k : ℝ)) (secant h r s m hh hne hm hs)
  simp only [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_sub hp, P_cast] at he
  rcases lt_or_gt_of_ne hne with hr | hr
  · rwa [max_eq_right hr.le, min_eq_left hr.le] at he
  · rw [max_eq_left hr.le, min_eq_right hr.le] at he
    rw [← neg_sub (r : ℝ) s, ← neg_sub (P 44 s) (P 44 r), mul_neg, neg_mul, neg_mul, he]

/-- Linear interpolation of *scaled* endpoint values; y is in the paper's units. -/
def along (d f r s : ℕ) (y : ℝ) : ℝ :=
  r + ((s : ℝ) - r) * ((U * y - d) / ((f : ℝ) - d))

theorem along_deriv (d f r s : ℕ) (y : ℝ) :
    HasDerivAt (along d f r s) (((s : ℝ) - r) * (U / ((f : ℝ) - d))) y := by
  unfold along
  simpa only [mul_one] using
    ((((((hasDerivAt_id' y).const_mul (U : ℝ)).sub_const (d : ℝ)).div_const ((f : ℝ) - d)).const_mul ((s : ℝ) - r)).const_add (r : ℝ))

theorem U_pos : 0 < (U : ℝ) := by exact_mod_cast (show 0 < U by decide)

theorem along_start (d f r s : ℕ) : along d f r s ((d : ℝ) / U) = r := by
  simp [along, mul_div_cancel₀ _ U_pos.ne']

theorem along_end (d f r s : ℕ) (hdf : d < f) :
    along d f r s ((f : ℝ) / U) = s := by
  have h : (f : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdf.ne')
  simp [along, mul_div_cancel₀ _ U_pos.ne', div_self h]

theorem line_integral {d f r s m : ℕ} (hdf : d < f)
    (hm : m ≤ 147) (hs : max r s - min r s = (f-d) * m) :
    (line (f-d) r s : ℝ) =
    44 * R * U * (∫ y in (d : ℝ)/U..(f : ℝ)/U, P 43 (along d f r s y)) := by
  by_cases he : r = s
  · subst s
    simp only [line, BEq.rfl, ite_true, Nat.cast_mul, Nat.cast_sub hdf.le, P_cast,
      along, sub_self, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    generalize (R : ℝ) = rr
    field_simp [U_pos.ne']
  have hs' := signed_secant (f-d) r s m (Nat.sub_pos_of_lt hdf) he hm hs
  rw [Nat.cast_sub hdf.le] at hs'
  have ht := integral_P 43 (by decide) ((d : ℝ)/U) ((f : ℝ)/U) _ _
    (along_deriv d f r s)
  rw [along_start, along_end _ _ _ _ hdf] at ht
  apply mul_right_cancel₀ (sub_ne_zero.mpr (show (s : ℝ) ≠ r by exact_mod_cast Ne.symm he))
  rw [hs', ← ht]
  have hf : (f : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdf.ne')
  push_cast
  generalize (R : ℝ) = rr
  field_simp
  ring

/-- y-secant of i x + j y when x has signed integral slope m. -/
theorem line_ij {i j d f u v : ℕ} {m : ℤ} (hi : i ≤ 21) (hj : j ≤ 21)
    (hdf : d < f) (hm : m.natAbs ≤ 6) (hv : (v : ℤ)-u = ((f : ℤ)-d)*m) :
    (line (f-d) (i*u+j*d) (i*v+j*f) : ℝ) =
    44 * R * U * (∫ y in (d : ℝ)/U..(f : ℝ)/U, P 43 (along d f (i*u+j*d) (i*v+j*f) y)) := by
  apply line_integral (m := ((i : ℤ)*m+j).natAbs) hdf
  · refine le_trans (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hi hm) hj
  · have he : ((i*v+j*f : ℕ) : ℤ) - ((i*u+j*d : ℕ) : ℤ) =
        ((f : ℤ)-d)*((i : ℤ)*m+j) := by
      push_cast
      linear_combination (i : ℤ) * hv
    have hdist (r s : ℕ) : max r s - min r s = ((s : ℤ)-r).natAbs := by omega
    rw [hdist, he, Int.natAbs_mul, show ((f : ℤ)-d).natAbs = f-d by omega]

theorem along_ij {d f : ℕ} (hdf : d < f) (i j u v : ℕ) (y : ℝ) :
    along d f (i*u+j*d) (i*v+j*f) y = i * along d f u v y + j * (U * y) := by
  have hf : (f : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdf.ne')
  unfold along
  push_cast
  field_simp
  ring

/-- A single term of (6.5) without its signed binomial weight. -/
def kernel (i j : ℕ) (x y : ℝ) : ℝ := max (1 - (i*x + j*y)/43) 0 ^ 42

/-- Strip integral in original coordinates, before denominator scaling. -/
def stripIntegral (i j d f a u v : ℕ) : ℝ :=
  ∫ y in (d : ℝ)/U..(f : ℝ)/U, ∫ x in (a : ℝ)/U..along d f u v y/U, kernel i j x y

theorem P42_eq (i j : ℕ) (x y : ℝ) :
    P 42 (i*(U*x) + j*(U*y)) = (43*(U : ℝ))^42 * kernel i j x y := by
  unfold P kernel
  rw [← mul_pow, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 43*(U : ℝ)), mul_zero]
  congr 2
  ring

theorem inner_integral {d f : ℕ} (hdf : d < f) (i j a u v : ℕ) (y : ℝ) :
    (43 * (i * (U : ℝ)) * (43 * (U : ℝ))^42) *
      (∫ x in (a : ℝ)/U..along d f u v y/U, kernel i j x y) =
    P 43 (along d f (i*a+j*d) (i*a+j*f) y) - P 43 (along d f (i*u+j*d) (i*v+j*f) y) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => i*(U*t) + j*(U*y)) (i*(U : ℝ)) x := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul (U : ℝ)).const_mul (i : ℝ)).add_const (j*(U*y)))
  have ht := integral_P 42 (by decide) ((a : ℝ)/U) (along d f u v y/U) _ _ hd
  simp only [P42_eq, intervalIntegral.integral_const_mul, mul_div_cancel₀ _ U_pos.ne',
    Nat.cast_ofNat, show (42 : ℝ) + 1 = 43 by norm_num] at ht
  rw [along_ij hdf, along_ij hdf, show along d f a a y = (a : ℝ) by simp [along]]
  simpa only [mul_assoc] using ht

theorem outer_integral {i j d f : ℕ} (a u v : ℕ) {m : ℤ} (hi : i ≤ 21) (hj : j ≤ 21)
    (hdf : d < f) (hm : m.natAbs ≤ 6) (hv : (v : ℤ)-u = ((f : ℤ)-d)*m) :
    (line (f-d) (i*a+j*d) (i*a+j*f) : ℝ) - line (f-d) (i*u+j*d) (i*v+j*f) =
    44 * R * U * (43 * (i * (U : ℝ)) * (43 * (U : ℝ))^42 * stripIntegral i j d f a u v) := by
  have hint (r s : ℕ) : IntervalIntegrable (fun y => P 43 (along d f r s y))
      volume ((d : ℝ)/U) ((f : ℝ)/U) := by
    have h : Continuous (along d f r s) :=
      continuous_iff_continuousAt.mpr fun t => (along_deriv d f r s t).continuousAt
    exact ((continuous_P 43).comp h).intervalIntegrable _ _
  rw [line_ij (u := a) (v := a) (m := 0) hi hj hdf (by decide) (by simp),
    line_ij hi hj hdf hm hv, ← mul_sub, ← intervalIntegral.integral_sub (hint _ _) (hint _ _)]
  simp_rw [← inner_integral hdf]
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem stripIntegral_nonneg {d f a u v : ℕ} (i j : ℕ) (hdf : d < f)
    (hu : a ≤ u) (hv : a ≤ v) : 0 ≤ stripIntegral i j d f a u v := by
  apply intervalIntegral.integral_nonneg
    (div_le_div_of_nonneg_right (by exact_mod_cast hdf.le) U_pos.le)
  intro y hy
  apply intervalIntegral.integral_nonneg_of_forall _ (fun x => Even.pow_nonneg (by decide) _)
  apply div_le_div_of_nonneg_right _ U_pos.le
  have hf : 0 < (f : ℝ) - d := sub_pos.mpr (by exact_mod_cast hdf)
  have h0 : 0 ≤ (U * y - d) / ((f : ℝ) - d) :=
    div_nonneg (sub_nonneg.mpr ((div_le_iff₀' U_pos).mp hy.1)) hf.le
  have h1 : (U * y - d) / ((f : ℝ) - d) ≤ 1 :=
    (div_le_one hf).mpr (sub_le_sub_right ((le_div_iff₀' U_pos).mp hy.2) _)
  have h1' := mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ u by exact_mod_cast hu))
    (sub_nonneg.mpr h1)
  have h0' := mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ v by exact_mod_cast hv)) h0
  unfold along
  linarith only [h1', h0']

/-- One exact integer evaluation of the strip, in the normalization of Strips.md. -/
theorem strip_integral {i j d f a u v : ℕ} {m : ℤ} (hi0 : 0 < i) (hi : i ≤ 21)
    (hj : j ≤ 21) (hdf : d < f) (hau : a ≤ u) (hav : a ≤ v)
    (hm : m.natAbs ≤ 6) (hv : (v : ℤ)-u = ((f : ℤ)-d)*m) :
    (strip i j d f a u v : ℝ) = (den : ℝ) / 4 * stripIntegral i j d f a u v := by
  have he := outer_integral a u v hi hj hdf hm hv
  have hle : line (f-d) (i*u+j*d) (i*v+j*f) ≤ line (f-d) (i*a+j*d) (i*a+j*f) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (stripIntegral_nonneg i j hdf hau hav))
  have hQ : ((Q / i : ℕ) : ℝ) * i = Q := by
    exact_mod_cast (show (Q / i) * i = Q from factExact i 21 hi0 hi)
  unfold strip
  rw [Nat.cast_mul, Nat.cast_sub hle, he]
  unfold den
  push_cast
  rw [← hQ]
  generalize (R : ℝ) = rr
  ring

#print axioms strip_integral

end Buchi.S6.Strips
