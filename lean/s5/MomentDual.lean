import MomentDualChoice

open ZMod
namespace Buchi.S5
open Buchi.S5.Dual

/-- The distance to zero in ℤ/tℤ is bounded by the chord on the character circle. -/
theorem moment_chord {t : ℕ} [NeZero t] (v : ZMod t) :
    4 * |(v.valMinAbs : ℝ)| ≤ (t : ℝ)*‖1 - stdAddChar v‖ := by
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hm : 2 * |(v.valMinAbs : ℝ)| ≤ t := by
    have hm' : 2 * v.valMinAbs.natAbs ≤ t := by
      have := natAbs_valMinAbs_le v
      omega
    have hi : (2:ℤ) * |v.valMinAbs| ≤ t := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm'
    exact_mod_cast hi
  let θ : ℝ := 2 * Real.pi * v.valMinAbs / t
  let d : ℝ := 2 * |(v.valMinAbs:ℝ)| / t
  have hd : d ≤ 1 := (div_le_one ht).mpr hm
  have hθ : |θ/2| = Real.pi/2*d := by
    unfold θ d
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  have hθ' : |θ/2| ≤ Real.pi := by
    rw [hθ]
    nlinarith [Real.pi_pos]
  have he : stdAddChar v = Complex.exp (Complex.I * (θ:ℂ)) := by
    conv_lhs => rw [← coe_valMinAbs v, stdAddChar_coe]
    unfold θ
    push_cast
    congr 1
    ring
  rw [he, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hθ', hθ]
  have hl := Real.le_sin_mul (show 0 ≤ d by unfold d; positivity) hd
  have hh : (t:ℝ) * d = 2 * |(v.valMinAbs : ℝ)| := by unfold d; field_simp
  linarith only [hh, mul_le_mul_of_nonneg_left hl ht.le]

/-- An elementary simultaneous approximation theorem, replacing the use of
Minkowski transference in the construction of small independent vectors. -/
theorem moment_approx {l t s : ℕ} [NeZero t] (hl : 0 < l) (hs : 0 < s) (z a : Fin l → ℤ)
    (h : ∀ b : Fin l → ℤ, (∀ i, |b i| ≤ 2*(s:ℤ)) → (t:ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0) :
    ∃ u : ℤ, ∃ w : Fin l → ℤ, ∀ i, (s:ℝ)*|((u*z i+(t:ℤ)*w i-a i:ℤ):ℝ)| ≤ 4*(l:ℝ)*t := by
  obtain ⟨u, hu⟩ := close_point (t := t) (z := z) h hl hs a
  have hd (i : Fin l) : (t:ℤ) ∣ (wave z a u i).valMinAbs - (u.valMinAbs*z i-a i) := by
    rw [← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, coe_valMinAbs, Int.cast_sub,
      Int.cast_mul, coe_valMinAbs, mul_comm u, wave, sub_self]
  choose w hw using hd
  refine ⟨u.valMinAbs, w, fun i => ?_⟩
  have he : u.valMinAbs*z i+(t:ℤ)*w i-a i = (wave z a u i).valMinAbs := by
    rw [← hw i]
    ring
  rw [he]
  linarith only [
    mul_le_mul_of_nonneg_left (moment_chord (wave z a u i)) (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg (α := ℝ) t),
    show (0:ℝ) ≤ (l:ℝ) * t by positivity]

#print axioms moment_approx
end Buchi.S5
