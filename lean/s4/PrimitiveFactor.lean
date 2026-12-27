import PlaceVector

open NumberField Module MordellPlaneCurves.AbcStatement

namespace Buchi.S4.Window.NF

/-- At each conjugate label the two radicands have a joint bound.
The factor from the archimedean triangle inequality is exactly log 2
after normalization by the field degree. -/
theorem factorBounds {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]
    (x a v : J → K) (h : ∀ j, v j ^ 2 = a j * x j) {Y : ℝ} (hy : 1 ≤ Y)
    (hx : ∀ j, absoluteLogHeight (x j) ≤ Y) (ha : ∀ j, absoluteLogHeight (a j) ≤ Y) :
    ∀ j, absoluteLogHeight (v j) + absoluteLogHeight (v j - a j) ≤ 5 * Y := by
  intro j
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hx' := (div_le_iff₀ hd).mp (hx j)
  have ha' := (div_le_iff₀ hd).mp (ha j)
  have hmul := Height.logHeight₁_mul_le (a j) (x j)
  rw [← h j, Height.logHeight₁_pow, Nat.cast_ofNat] at hmul
  have hsub := Height.logHeight₁_sub_le (v j) (a j)
  rw [NumberField.totalWeight_eq_finrank] at hsub
  have hlog := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ Y by linarith [Real.log_two_lt_d9]) hd.le
  unfold absoluteLogHeight
  rw [← add_div, div_le_iff₀ hd]
  linarith only [hx', ha', hmul, hsub, hlog, mul_pos (zero_lt_one.trans_le hy) hd]

#print axioms factorBounds
end Buchi.S4.Window.NF
