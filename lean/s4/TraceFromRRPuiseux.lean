import TraceFromRRGalois

open NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K] {n d e : ℕ} {l P : ℝ}

theorem Effective.mono {u : Place K → ℝ} {X Y : ℝ} (hu : Effective u X) (h : X ≤ Y) :
    Effective u Y := ⟨hu.one,fun s => (hu.mass s).trans h⟩

/-- Numerical part of the two Bilu–Borichev bounds in §4.2. Here P is
the projective height of the local equation, not a polynomial itself. -/
theorem puiseuxCost (hl : 1 ≤ l) (hn' : 0 < n) (hn : n ≤ B) (hd : d ≤ B) (he : e ≤ B)
    (hp : P ≤ (B:ℝ)^7*l) :
    P + Real.log 3 ≤ (B:ℝ)^9*l ∧
    (3*(n:ℝ)-1)*P + 3*n*Real.log ((d:ℝ)*n) + 7*e*n ≤ (B:ℝ)^9*l := by
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn')
  have ht : (n:ℝ) ≤ B := Nat.cast_le.mpr hn
  have hlog : Real.log ((d:ℝ)*n) ≤ (B:ℝ)*B :=
    (Real.log_le_self (by positivity)).trans (mul_le_mul (Nat.cast_le.mpr hd) ht
      (by positivity) (by positivity))
  constructor
  · have ha : (B:ℝ)^7 + 3 ≤ (B:ℝ)^9 :=
      by exact_mod_cast (by decide +kernel : B^7+3 ≤ B^9)
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hl))
    rw [add_mul]
    exact add_le_add hp ((Real.log_le_self (by norm_num)).trans
      (le_mul_of_one_le_right (by norm_num) hl))
  have h₁ : (3*(n:ℝ)-1)*P ≤ (3*(B:ℝ))*((B:ℝ)^7*l) :=
    (mul_le_mul_of_nonneg_left hp (by linarith only [hn0])).trans
      (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
        (mul_le_mul_of_nonneg_left ht (by norm_num))) (by positivity))
  have h₂ : 3*(n:ℝ)*Real.log ((d:ℝ)*n) ≤ 3*(B:ℝ)*(B*B) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (by gcongr)
  have h₃ : 7*(e:ℝ)*n ≤ 7*(B:ℝ)*B := by gcongr
  have hu : 3*(B:ℝ)*B^7 + 3*(B:ℝ)*(B*B) + 7*(B:ℝ)*B ≤ (B:ℝ)^9 :=
    by exact_mod_cast (by decide +kernel : 3*B*B^7+3*B*(B*B)+7*B*B ≤ B^9)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (zero_le_one.trans hl))
  rw [add_mul,add_mul,mul_assoc _ _ l]
  exact add_le_add (add_le_add h₁ (h₂.trans (le_mul_of_one_le_right (by positivity) hl)))
    (h₃.trans (le_mul_of_one_le_right (by positivity) hl))

/-- Conversion of the per-place coefficient and mass inequalities of
the Puiseux theorem. No appeal to that theorem as an axiom is made. -/
theorem Row.bounded_of_puiseux (r : Row K) (κ : ℕ) (hl : 1 ≤ l)
    (hn' : 0 < n) (hn : n ≤ B) (hd : d ≤ B) (he : 0 < r.e) (he' : r.e ≤ B)
    (hk : r.order ≤ 6*B^3) (hp : P ≤ (B:ℝ)^7*l)
    (hα : ∀ α, r.origin = some α → absoluteLogHeight α ≤ (B:ℝ)^5*l)
    (u w : Place K → ℝ) (hu : Effective u (P + Real.log 3))
    (hw : Effective w ((3*(n:ℝ)-1)*P + 3*n*Real.log ((d:ℝ)*n) + 7*r.e*n))
    (hinit : ∀ t < κ, PowerSeries.coeff t r.ordinate = 0)
    (hjet : ∀ p t, κ ≤ t → t ≤ r.order → v p (PowerSeries.coeff t r.ordinate) ≤
      u p * w p ^ ((t:ℝ)/r.e - ((κ / r.e : ℕ) : ℝ))) :
    r.Bounded l := by
  obtain ⟨h₁,h₂⟩ := puiseuxCost hl hn' hn hd he' hp
  refine ⟨he,hk,hα,u,w,hu.mono h₁,hw.mono h₂,?_⟩
  intro p t ht
  have hn₁ := zero_le_one.trans (hu.one p)
  rcases lt_or_ge t κ with h|h
  · rw [hinit t h,map_zero]
    exact mul_nonneg hn₁ (pow_nonneg (zero_le_one.trans (hw.one p)) _)
  apply (hjet p t h ht).trans
  apply mul_le_mul_of_nonneg_left _ hn₁
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (hw.one p)
  exact (sub_le_self _ (by positivity)).trans
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ r.e from he)))

#print axioms Row.bounded_of_puiseux
end Buchi.S4.Window.NF.RR
