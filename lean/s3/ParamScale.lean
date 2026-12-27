import SamplingMinors
import ParamOrbit

/-! §3: recover both rational scales from two independent coefficient
ratios. We use the exact height law for integer powers, so division by
the nonzero integer determinant only improves the bound. -/

open Height Buchi.S4 Buchi.S4.Window
noncomputable section
namespace Buchi.S3.Param

variable {x y : ℚ} {d n : ℕ} {M l : ℝ} {a b c e : ℤ}

private theorem adjBound {r s : ℚ} (_hM : 0 ≤ M) (hb : b.natAbs ≤ d) (he : e.natAbs ≤ d)
    (h : a*e-c*b ≠ 0) (hr : logHeight₁ r ≤ M) (hs : logHeight₁ s ≤ M)
    (heq : x^(a*e-c*b) = r^e * (s^b)⁻¹) :
    logHeight₁ x ≤ 2 * d * M := by
  have hn : 1 ≤ ((a*e-c*b).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr h
  calc
    _ ≤ logHeight₁ (x^(a*e-c*b)) := by
      rw [logHeight₁_zpow]
      exact le_mul_of_one_le_left (zero_le_logHeight₁ x) hn
    _ ≤ logHeight₁ (r^e) + logHeight₁ ((s^b)⁻¹) := heq ▸ logHeight₁_mul_le _ _
    _ ≤ (d:ℝ) * M + (d:ℝ) * M := by
      rw [logHeight₁_inv, logHeight₁_zpow, logHeight₁_zpow]
      gcongr
    _ = _ := by ring

theorem twoPowers (hx : x ≠ 0) (hy : y ≠ 0) (hM : 0 ≤ M)
    (ha : a.natAbs ≤ d) (hb : b.natAbs ≤ d) (hc : c.natAbs ≤ d) (he : e.natAbs ≤ d)
    (h : a*e-c*b ≠ 0)
    (hr : logHeight₁ (x^a * y^b) ≤ M) (hs : logHeight₁ (x^c * y^e) ≤ M) :
    logHeight₁ x ≤ 2*d*M ∧ logHeight₁ y ≤ 2*d*M := by
  constructor
  · apply adjBound hM hb he h hr hs
    rw [zpow_sub₀ hx, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul, mul_comm b e, ← div_eq_mul_inv,
      mul_div_mul_right _ _ (zpow_ne_zero _ hy)]
  · apply adjBound hM ha hc (show b*c-e*a ≠ 0 by intro ht; apply h; linarith) hr hs
    rw [zpow_sub₀ hy, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul, mul_comm a c, ← div_eq_mul_inv,
      mul_div_mul_left _ _ (zpow_ne_zero _ hx)]

def scaled (F : Binary) (x y : ℚ) (m : SampleIndex n) : ℚ :=
  F.coeff m.val * (x^(m.val 0) * y^(m.val 1))

def delta (m k : SampleIndex n) (i : Fin 2) : ℤ := (m.val i:ℤ) - k.val i

def independent (m p k : SampleIndex n) : Prop :=
  delta m k 0 * delta p k 1 - delta p k 0 * delta m k 1 ≠ 0

theorem delta_le (m k : SampleIndex n) (i : Fin 2) (hn : n ≤ d) :
    (delta m k i).natAbs ≤ d := by
  have hm : m.val i < n+1 := ((indexEmbedding n m) i).isLt
  have hk : k.val i < n+1 := ((indexEmbedding n k) i).isLt
  unfold delta
  omega

variable {F : Binary}

theorem scaled_ne (hx : x ≠ 0) (hy : y ≠ 0) {m : SampleIndex n}
    (hm : F.coeff m.val ≠ 0) : scaled F x y m ≠ 0 := by
  unfold scaled
  exact mul_ne_zero (by exact_mod_cast hm) (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))

theorem ratioHeight (hx : x ≠ 0) (hy : y ≠ 0) {m k : SampleIndex n}
    (hm : F.coeff m.val ≠ 0) (hk : F.coeff k.val ≠ 0) (hF : coeffLogSup F ≤ l)
    (h : logHeight₁ (scaled F x y m / scaled F x y k) ≤ M) :
    logHeight₁ (x^delta m k 0 * y^delta m k 1) ≤ M + (l+l) := by
  have hc (i) : logHeight₁ ((F.coeff i : ℤ) : ℚ) ≤ l := by
    have h' := (coeffHeight_le F i).trans hF
    rw [MvPolynomial.coeff_map, algebraMap_int_eq, eq_intCast] at h'
    simpa [MordellPlaneCurves.AbcStatement.absoluteLogHeight] using h'
  have hq := logHeight₁_mul_le (F.coeff k.val:ℚ) (F.coeff m.val:ℚ)⁻¹
  rw [logHeight₁_inv] at hq
  have he : x^delta m k 0 * y^delta m k 1 =
      (scaled F x y m / scaled F x y k) * ((F.coeff k.val:ℚ) * (F.coeff m.val:ℚ)⁻¹) := by
    have hm' : (F.coeff m.val:ℚ) ≠ 0 := by exact_mod_cast hm
    have hk' : (F.coeff k.val:ℚ) ≠ 0 := by exact_mod_cast hk
    unfold delta scaled
    rw [zpow_sub₀ hx, zpow_sub₀ hy]
    simp only [zpow_natCast]
    field_simp
  rw [he]
  exact (logHeight₁_mul_le _ _).trans (add_le_add h (hq.trans (add_le_add (hc _) (hc _))))

theorem scales {m p k : SampleIndex n}
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : n ≤ B) (hl : 1 ≤ l)
    (hF : coeffLogSup F ≤ l) (hm : F.coeff m.val ≠ 0) (hp : F.coeff p.val ≠ 0)
    (hk : F.coeff k.val ≠ 0) (hmp : independent m p k)
    (h : ∀ i : SampleIndex n, logHeight₁ (scaled F x y i / scaled F x y k) ≤ (B:ℝ)^43*l) :
    logHeight₁ x ≤ (B:ℝ)^45*l ∧ logHeight₁ y ≤ (B:ℝ)^45*l := by
  have h₁ := ratioHeight hx hy hm hk hF (h m)
  have h₂ := ratioHeight hx hy hp hk hF (h p)
  have ht := twoPowers hx hy (by positivity) (delta_le m k 0 hn) (delta_le m k 1 hn)
    (delta_le p k 0 hn) (delta_le p k 1 hn) hmp h₁ h₂
  have hB : 6 ≤ (B:ℝ) := by exact_mod_cast (show 6 ≤ B by decide)
  have h3 : l ≤ (B:ℝ)^43*l := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith : 1 ≤ (B:ℝ)))
  have hb : 2*(B:ℝ)*((B:ℝ)^43*l + (l+l)) ≤ (B:ℝ)^45*l := by
    calc
      _ ≤ 2*(B:ℝ)*(3*((B:ℝ)^43*l)) := by gcongr; linarith
      _ = 6 * ((B:ℝ)^44*l) := by ring
      _ ≤ (B:ℝ) * ((B:ℝ)^44*l) := by gcongr
      _ = _ := by ring
  exact ⟨ht.1.trans hb, ht.2.trans hb⟩

#print axioms scales
end Buchi.S3.Param
