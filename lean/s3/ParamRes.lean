import ParamPoint
import ParamChoice

open Polynomial
noncomputable section
namespace Buchi.S3.Param

variable {W U V : ℤ[X]} {a : ℕ} {x z r s : ℤ} {M : ℝ}

private theorem resBound (W U : ℤ[X]) (a : ℕ) (hM : 0 ≤ M)
    (hw : ∀ i, |(W.coeff i : ℝ)| ≤ M) (hu : ∀ i, |(U.coeff i : ℝ)| ≤ M) :
    |(W.resultant U a a : ℝ)| ≤ ((a:ℝ)+a)^(a+a) * M^(a+a) := by
  let f := Int.castRingHom ℝ
  let A := sylvester (W.map f) (U.map f) a a
  have h (i j) : |A i j| ≤ M := by
    unfold A sylvester
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · rw [Matrix.of_apply, Fin.addCases_left]
      split
      · simpa [coeff_map, f] using hu (i.val - j'.val)
      · simpa using hM
    · rw [Matrix.of_apply, Fin.addCases_right]
      split
      · simpa [coeff_map, f] using hw (i.val - j'.val)
      · simpa using hM
  have he := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) h
  rw [Fintype.card_fin, nsmul_eq_mul] at he
  change |resultant (W.map f) (U.map f) a a| ≤ _ at he
  rw [resultant_map_map] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le_pow (a+a)) (by positivity))

private theorem logRes {R : ℤ} (ha : 0 < a) (hm : (a:ℝ) ≤ M)
    (hR : R ≠ 0)
    (hr : |(R:ℝ)| ≤ ((a:ℝ)+a)^(a+a) * (((a:ℝ)+1)*Real.exp M)^(a+a)) :
    Real.log |(R:ℝ)| ≤ 8 * a * M := by
  have ht := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Nat.cast_add] at ht
  have h : Real.log ((a:ℝ)+a) + (Real.log ((a:ℝ)+1) + M) ≤ 4*M := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < a+a by positivity),
      Real.log_le_sub_one_of_pos (show (0:ℝ) < a+1 by positivity)]
  rw [← mul_add] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

/-- Bound the denominator at the integral point. -/
theorem denominatorBound (ha : 0 < a) (hw : W.natDegree = a)
    (hu : U.natDegree ≤ a) (hv : V.natDegree ≤ a)
    (hb : ∀ t : AlgebraicClosure ℚ, aeval t W = 0 → aeval t U ≠ 0 ∨ aeval t V ≠ 0)
    (hm : (a:ℝ) ≤ M)
    (cw : ∀ i, |(W.coeff i : ℝ)| ≤ Real.exp M)
    (cu : ∀ i, |(U.coeff i : ℝ)| ≤ Real.exp M)
    (cv : ∀ i, |(V.coeff i : ℝ)| ≤ Real.exp M)
    (hrs : IsCoprime r s) (h0 : point a r s W ≠ 0)
    (hx : x * point a r s W = point a r s U)
    (hz : z * point a r s W = point a r s V) :
    Real.log |(point a r s W : ℝ)| ≤ 8 * a * M := by
  have hW : W ≠ 0 := by rintro rfl; simp [point] at h0
  obtain ⟨l,hl,h⟩ := choosePencil hW hw hb
  have hn := res_ne hW hw (pencil_degree hu hv l) h
  have hd : point a r s W ∣ point a r s (pencil U V l) := by
    have he : point a r s (pencil U V l) = point a r s U + (l:ℤ) * point a r s V := by
      simp only [point, pencil, homogenize_add, homogenize_C_mul, map_add, map_mul,
        MvPolynomial.eval_C]
    rw [he, ← hx, ← hz, ← mul_assoc]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hd' := resultant_dvd_of_point ha hw.le (pencil_degree hu hv l) hrs dvd_rfl hd
  have he : |point a r s W| ≤ |W.resultant (pencil U V l) a a| :=
    Int.le_of_dvd (abs_pos.mpr hn) (by simpa using hd')
  refine (Real.log_le_log (by positivity) (show |(point a r s W:ℝ)| ≤
    |(W.resultant (pencil U V l) a a:ℝ)| by exact_mod_cast he)).trans ?_
  apply logRes ha hm hn
  apply resBound _ _ _ (by positivity)
  · intro i
    exact (cw i).trans (le_mul_of_one_le_left (by positivity) (by simp))
  · intro i
    unfold pencil
    rw [coeff_add, coeff_C_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
    calc
      _ ≤ Real.exp M + (a:ℝ)*Real.exp M :=
        add_le_add (cu i) (mul_le_mul (by exact_mod_cast hl) (cv i) (by positivity) (by positivity))
      _ = _ := by ring

#print axioms denominatorBound
end Buchi.S3.Param
