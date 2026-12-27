import MomentDominantMatrix

namespace Buchi.S5

private theorem moment_power {l : ℕ} (hl : 5 ≤ l) :
    4 * (((l : ℝ)+2) * (4*l) + 1) ≤ (l : ℝ)^l := by
  have hx : 5 ≤ (l : ℝ) := by exact_mod_cast hl
  calc
    _ ≤ 25 * (l : ℝ)^2 := by nlinarith
    _ ≤ (l : ℝ)^4 := by
      have hs : 25 ≤ (l : ℝ)^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- Error plus target length (including one unit of rounding) fits
    the bound used for the subsequent interpolation. -/
theorem moment_absorb {l : ℕ} (hl : 5 ≤ l) {s t c h : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (he : Real.exp (4*c*h) ≤ 4*s) :
    ((l : ℝ)+2) * (4*l*t/s) + 1 ≤ (l : ℝ)^l * t * Real.exp (-4*c*h) := by
  have ht : 0 ≤ t := hs.le.trans hst
  rw [show -4*c*h = -(4*c*h) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ (((l : ℝ)+2) * (4*l*t/s) + 1) * (4*s) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 4 * (((l : ℝ)+2) * (4*l) * t + s) := by field_simp
    _ ≤ 4 * (((l : ℝ)+2) * (4*l) + 1) * t := by linarith only [hst]
    _ ≤ _ := mul_le_mul_of_nonneg_right (moment_power hl) ht

/-- Take the largest admissible half-width. The trivial relation t e₀
    certifies that the modulus is large enough to absorb rounding. -/
theorem moment_width {l t : ℕ} [NeZero t] (hl : 0 < l) (z : Fin l → ℤ)
    {E : ℝ} (he : 2 ≤ E)
    (hex : ∀ b : Fin l → ℤ, (∀ i, |(b i : ℝ)| ≤ E) →
      (t : ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0) :
    ∃ s : ℕ, 0 < s ∧ s ≤ t ∧ 2*(s : ℝ) ≤ E ∧ E ≤ 4*(s : ℝ) := by
  have hEt : E < (t : ℝ) := by
    by_contra! ht
    have hb := hex (fun _ => (t : ℤ)) (by intro i; simpa using ht)
      (by rw [← Finset.mul_sum]; exact dvd_mul_right _ _) ⟨0,hl⟩
    exact (Int.natCast_ne_zero.mpr (NeZero.ne t)) hb
  let s := ⌊E/2⌋₊
  have hs : 0 < s := Nat.floor_pos.mpr (by linarith)
  have hsl : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsu : (s : ℝ) ≤ E/2 := Nat.floor_le (by linarith)
  have hsd : E/2 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨s, hs, ?_, by linarith, by linarith⟩
  exact_mod_cast (show (s : ℝ) ≤ t by linarith)

/-- Construct a full-rank integral family in ℤz+tℤˡ, given the simultaneous
    approximation estimate for targets at every admissible width. -/
theorem moment_dominant_of_approx {l t : ℕ} [NeZero t] (hl : 5 ≤ l)
    (c h : ℝ) (he : 2 ≤ Real.exp (4*c*h)) (z : Fin l → ℤ)
    (hex : ∀ b : Fin l → ℤ, (∀ i, |(b i : ℝ)| ≤ Real.exp (4*c*h)) →
      (t : ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0)
    (happrox : ∀ s : ℕ, 0 < s →
      (∀ b : Fin l → ℤ, (∀ i, |b i| ≤ 2*(s : ℤ)) →
        (t : ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0) →
      ∀ a : Fin l → ℤ, ∃ u : ℤ, ∃ w : Fin l → ℤ, ∀ i,
        (s : ℝ)*|((u*z i+(t : ℤ)*w i-a i : ℤ) : ℝ)| ≤ 4*(l : ℝ)*t) :
    ∃ W : Fin l → Fin l → ℤ, (Matrix.of W).det ≠ 0 ∧
      (∀ r, ∃ (u : ℤ) (w : Fin l → ℤ), ∀ j, W r j = u*z j + (t : ℤ)*w j) ∧
      ∀ r j, |(W r j : ℝ)| ≤ (l : ℝ)^l * t * Real.exp (-4*c*h) := by
  obtain ⟨s,hs,hst,hsE,hEs⟩ := moment_width (by omega) z he hex
  have hsmall (b : Fin l → ℤ) (hb : ∀ i, |b i| ≤ 2*(s : ℤ)) :
      (t : ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0 :=
    hex b (fun i => le_trans (by exact_mod_cast hb i) hsE)
  let R := 4*(l : ℝ)*t/s
  choose u w hw using fun r : Fin l => happrox s hs hsmall (momentTarget R r)
  let W := fun r j => u r*z j + (t : ℤ)*w r j
  have hW (r j : Fin l) : |(W r j : ℝ) - (momentTarget R r j : ℝ)| ≤ R := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hs : (0 : ℝ) < s)).mpr
    rw [mul_comm, ← Int.cast_sub]
    exact hw r j
  obtain ⟨hdet,hbound⟩ := moment_matrix (show 0 ≤ R by unfold R; positivity) W hW
  exact ⟨W,hdet,fun r => ⟨u r,w r,fun _ => rfl⟩,
    fun r j => (hbound r j).trans
      (moment_absorb hl (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hst) hEs)⟩

#print axioms moment_dominant_of_approx
end Buchi.S5
