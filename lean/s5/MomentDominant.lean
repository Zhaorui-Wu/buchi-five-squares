import MomentDominantBounds
import MomentCombine

namespace Buchi.S5

/-- The simultaneous approximation estimate used in the moment argument. -/
abbrev MomentApprox : Prop :=
  ∀ {l t s : ℕ} [NeZero t], 0 < l → 0 < s → ∀ z a : Fin l → ℤ,
    (∀ b : Fin l → ℤ, (∀ i, |b i| ≤ 2*(s : ℤ)) →
      (t : ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0) →
    ∃ u : ℤ, ∃ w : Fin l → ℤ, ∀ i,
      (s : ℝ)*|((u*z i+(t : ℤ)*w i-a i : ℤ) : ℝ)| ≤ 4*(l : ℝ)*t

/-- The same size margin used in the grid interpolation ensures the
    approximation interval has a positive integral half-width. -/
theorem moment_margin_exp (D : ℕ) (c h : ℝ) (hD : 2 ≤ D)
    (hmargin : ((2*D+1 : ℕ):ℝ)^(2*D+2) * (D+1 : ℝ) < Real.exp (2*c*h)) :
    2 ≤ Real.exp (4*c*h) := by
  have hD' : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hn : (1 : ℝ) ≤ ((2*D+1 : ℕ):ℝ) := by simp
  have h1 := one_le_pow₀ hn (n := 2*D+2)
  have he : 2 ≤ Real.exp (2*c*h) :=
    le_trans (by linarith) ((le_mul_of_one_le_left (by positivity) h1).trans hmargin.le)
  rw [show 4*c*h = 2*c*h + 2*c*h by ring, Real.exp_add]
  nlinarith

/-- A short-relation exclusion at a successful shift supplies the
    nonsingular Hankel moments once the approximation theorem is given. -/
theorem moment_of_approx (D : ℕ) (t y : ℤ) (c h : ℝ) (hD : 2 ≤ D) (ht : 0 < t)
    (hex : ∀ b : Fin (2*D+1) → ℤ, (∀ i, |(b i : ℝ)| ≤ Real.exp (4*c*h)) →
      t ∣ ∑ i, b i*y^i.val → ∀ i, b i = 0)
    (hmargin : ((2*D+1 : ℕ):ℝ)^(2*D+2) * (D+1 : ℝ) < Real.exp (2*c*h))
    (happrox : MomentApprox) :
    ∃ (u : ℤ) (v w : ℕ → ℤ), 0 ≤ u ∧ u < t ∧
      (Matrix.of (fun i j : Fin (D+1) => v (i.val+j.val))).det ≠ 0 ∧
      ∀ j ≤ 2*D, v j = u*y^j + t*w j ∧ |(v j : ℝ)| ≤ t*Real.exp (-2*c*h) ∧
        |w j| ≤ 1+|y|^j := by
  lift t to ℕ using ht.le
  have ht' : 0 < t := by exact_mod_cast ht
  let _ : NeZero t := ⟨ht'.ne'⟩
  let z := fun j : Fin (2*D+1) => y^j.val
  obtain ⟨W,hW,hrep,hsize⟩ := moment_dominant_of_approx (t := t) (by omega)
    c h (moment_margin_exp D c h hD hmargin) z hex
    (fun s hs hs' a => happrox (by omega) hs z a hs')
  exact moment_combine D t y c h W ht hW hrep (by simpa only [Int.cast_natCast] using hsize)
    hmargin

#print axioms moment_of_approx
end Buchi.S5
