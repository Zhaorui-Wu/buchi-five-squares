import PrimitiveCommon
open MordellPlaneCurves.Arithmetic.PlaneModel
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

/-- A single rational denominator and an archimedean house bound. -/
structure House (z : AA) (d : ℕ) (Y : ℝ) : Prop where
  pos : 0 < d
  den : (d : ℝ) ≤ Real.exp Y
  integral : IsIntegral ℤ ((d : AA) * z)
  arch : ∀ σ : AA →+* ℂ, ‖σ z‖ ≤ Real.exp Y

variable {x z : AA} {d e : ℕ} {Y W : ℝ}

theorem House.nonneg (h : House z d Y) : 0 ≤ Y :=
  Real.one_le_exp_iff.mp ((Nat.one_le_cast.mpr h.pos).trans h.den)

/-- Take the projective height of [d z : d]. The field need only contain z,
not the coefficients or even a specified splitting field. -/
theorem House.scalar (h : House z d Y) : scalarBound z (Y + Y) := by
  intro L _ t ht
  have hd : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  let f : Fin 2 → L := ![(d : L) * t, (d : L)]
  have hi : IsIntegral ℤ ((d : L) * t) := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := AA)).mp
    rw [map_mul,map_natCast]
    change IsIntegral ℤ ((d:AA) * (t:AA))
    rw [ht]
    exact h.integral
  have hb : tuple f ≤ Y + Y := by
    apply integralBasisBound f (add_nonneg h.nonneg h.nonneg)
    · intro σ i
      let : Algebra L ℂ := σ.toAlgebra
      have : Algebra.IsAlgebraic L AA := Algebra.IsAlgebraic.tower_top (K := ℚ) L
      let τ : AA →ₐ[L] ℂ := IsAlgClosed.lift
      have ht' : σ t = τ z := ht ▸ (τ.commutes t).symm
      fin_cases i
      · change ‖σ ((d : L) * t)‖ ≤ _
        rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,ht',Real.exp_add]
        exact mul_le_mul h.den (h.arch τ.toRingHom) (norm_nonneg _) (Real.exp_pos _).le
      · change ‖σ (d : L)‖ ≤ _
        rw [map_natCast,Complex.norm_natCast]
        exact h.den.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right h.nonneg))
    · intro i
      fin_cases i
      · exact hi
      · exact isIntegral_natCast d
  have he : ![(d : L) * t, (d : L)] = affine f ∘ some := rfl
  have hq := Height.logHeight₁_div_eq_logHeight ((d : L) * t) d
  rw [mul_div_cancel_left₀ _ hd,he] at hq
  unfold absoluteLogHeight
  rw [hq]
  exact (div_le_div_of_nonneg_right (Height.logHeight_comp_le _ _) (by positivity)).trans hb

theorem House.mul (hx : House x d Y) (hz : House z e W) : House (x*z) (d*e) (Y+W) where
  pos := Nat.mul_pos hx.pos hz.pos
  den := by
    rw [Nat.cast_mul,Real.exp_add]
    exact mul_le_mul hx.den hz.den (by positivity) (by positivity)
  integral := by
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact hx.integral.mul hz.integral
  arch σ := by
    rw [map_mul,norm_mul,Real.exp_add]
    exact mul_le_mul (hx.arch σ) (hz.arch σ) (norm_nonneg _) (by positivity)

theorem House.add (hx : House x d Y) (hz : House z e W) : House (x+z) (d*e) (Y+W+1) where
  pos := Nat.mul_pos hx.pos hz.pos
  den := by
    rw [Nat.cast_mul]
    apply le_trans _ (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
    rw [Real.exp_add]
    exact mul_le_mul hx.den hz.den (by positivity) (by positivity)
  integral := by
    rw [Nat.cast_mul, mul_add, mul_right_comm, mul_assoc _ (e:AA) z]
    exact (hx.integral.mul (isIntegral_natCast e)).add ((isIntegral_natCast d).mul hz.integral)
  arch σ := by
    rw [map_add,Real.exp_add]
    apply (norm_add_le _ _).trans
    have ha := (hx.arch σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hz.nonneg))
    have hb := (hz.arch σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hx.nonneg))
    apply (add_le_add ha hb).trans
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1:ℝ)]) (by positivity)

#print axioms House.scalar
end Buchi.S4.Window.NF
