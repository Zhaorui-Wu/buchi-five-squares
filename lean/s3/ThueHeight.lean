import CubicReturn
import MordellReturnWindow

/-! §3: arithmetic return for a Thue equation of degree at least four.
The plane model and its geometric genus certificate are inputs. -/

open MvPolynomial MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4

namespace Buchi.S3.Thue
variable {G : MvPolynomial (Fin 2) ℤ} {r s Z W : ℤ} {a d : ℕ} {l : ℝ}

theorem thueHeight (mit : MordellPlaneCurves.Statement)
    (hdeg : G.totalDegree ≤ d)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ (d : ℝ)^49 * l)
    (hp : eval ![(r : ℚ), (s : ℚ)] (map (algebraMap ℤ ℚ) G) = 0)
    (hrs : 0 < max |r| |s|) :
    Real.log (max |(r : ℝ)| |(s : ℝ)|) ≤
      (15 * (d : ℝ)) ^ (2 * 10 ^ 9 : ℕ) * (1 + (d : ℝ)^49 * l) +
      (15 * (d : ℝ)) ^ (4 * 10 ^ 16 : ℕ) := by
  have hd : (map (algebraMap ℤ ℚ) G).totalDegree ≤ G.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  apply le_trans _ (rationalMordell mit (hd.trans hdeg) hG
    (fun i => (coeffHeight_le G i).trans hc) hp)
  rw [integralLogHeight, integralLogHeight]
  have h : (0 : ℝ) < max |(r : ℝ)| |(s : ℝ)| := by exact_mod_cast hrs
  have castAbs (z : ℤ) : |(z : ℝ)| ≤ (↑(max z.natAbs 1) : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (le_max_left _ _)
  rcases le_total |(r : ℝ)| |(s : ℝ)| with e | e
  · rw [max_eq_right e] at h ⊢
    exact (Real.log_le_log h (castAbs s)).trans (le_max_right _ _)
  · rw [max_eq_left e] at h ⊢
    exact (Real.log_le_log h (castAbs r)).trans (le_max_left _ _)

private theorem projectionBudget (N n : ℕ) {D : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ l) :
    D * ((15*D)^N * (1 + D^49 * l) + (15*D)^n) + D^47 * l + Real.log (D+1) ≤
      (15*D)^(N+100) * l + (15*D)^(n+10) := by
  have h0 : 1 ≤ 15*D := by linarith
  have h1 : D ≤ 15*D := by linarith
  have h2 : 1 ≤ D^49 * l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hl
  have h3 : D^50 * l ≤ (15*D)^N * (D^50 * l) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ h0)
  have h4 : D^47 * l ≤ D^50 * l := by gcongr; norm_num
  have h5 : Real.log (D+1) ≤ D^50 * l := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hl)
    have h := Real.log_le_sub_one_of_pos (show 0 < D+1 by positivity)
    rw [add_sub_cancel_right] at h
    exact h.trans (le_self_pow₀ hd (by decide))
  have h6 : 4 * D^50 ≤ (15*D)^100 := by
    calc
      _ ≤ (15*D) * (15*D)^50 := by gcongr; linarith
      _ = (15*D)^51 := (pow_succ' _ 50).symm
      _ ≤ _ := pow_le_pow_right₀ h0 (by decide)
  rw [mul_add D, add_assoc _ (D^47 * l), add_right_comm _ (D * (15*D)^n)]
  apply add_le_add
  · calc
      _ ≤ D * ((15*D)^N * (D^49 * l + D^49 * l)) +
          ((15*D)^N * (D^50 * l) + (15*D)^N * (D^50 * l)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_left h2 _) (by positivity)) (by positivity))
          (add_le_add (h4.trans h3) (h5.trans h3))
      _ = (15*D)^N * (4 * D^50) * l := by ring
      _ ≤ (15*D)^N * (15*D)^100 * l := by gcongr
      _ = _ := by rw [pow_add]
  · rw [pow_add, mul_comm D]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_self_pow₀ h0 (by decide))) (by positivity)

/-- The two exponents absorb both the loss from evaluating the numerator
of the projective parametrization and the factor of d on its log height. -/
theorem thueReturn (mit : MordellPlaneCurves.Statement) (N : ℕ → ℤ)
    (hd : 1 ≤ d) (hl : 1 ≤ l) (hdeg : G.totalDegree ≤ d)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ (d : ℝ)^49 * l)
    (hp : eval ![(r : ℚ), (s : ℚ)] (map (algebraMap ℤ ℚ) G) = 0)
    (ha : a ≤ d) (hZ : 0 < Z) (hW : W ≠ 0) (hrs : 0 < max |r| |s|)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp ((d : ℝ)^47 * l)) :
    Real.log Z ≤ (15 * (d : ℝ)) ^ (2 * 10 ^ 9 + 100 : ℕ) * l +
      (15 * (d : ℝ)) ^ (4 * 10 ^ 16 + 10 : ℕ) := by
  have ht := thueHeight mit hdeg hG hc hp hrs
  have h := Cubic.projectionHeight N (Nat.cast_le.mpr ha) hZ hW hrs hz hn
  apply h.trans
  apply le_trans _ (projectionBudget _ _ (by exact_mod_cast hd) hl)
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) _) _

open Buchi.S4.Window

private theorem toMajorant {h : ℝ} (hh : 0 ≤ h) :
    (15 * (B : ℝ)) ^ (2 * 10 ^ 9 + 100 : ℕ) * L h +
      (15 * (B : ℝ)) ^ (4 * 10 ^ 16 + 10 : ℕ) ≤ majorant h := by
  have ht : 0 ≤ Real.log (tower 210) := Real.log_natCast_nonneg _
  have hL := zero_le_one.trans (lambda_one hh)
  have hb : 15 * (B : ℝ) ≤ dy 213 :=
    le_trans (by gcongr; norm_num) base_bound
  have hk : (15 * (B : ℝ)) ^ (2 * 10 ^ 9 + 100 : ℕ) ≤ dy K := by
    apply (pow_le_pow_left₀ (by positivity) hb _).trans
    rw [dy_pow]
    exact dy_mono (by decide)
  unfold majorant
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact add_le_add_left (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right hk hL) (by positivity)) _

/-- At the fixed degree cap of §2, the degree-at-least-four branch
therefore excludes the same window as §4. -/
theorem thueWindow (mit : MordellPlaneCurves.Statement) (N : ℕ → ℤ)
    {H : ℕ} (hdeg : G.totalDegree ≤ B)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ (B : ℝ)^49 * L (Real.log H))
    (hp : eval ![(r : ℚ), (s : ℚ)] (map (algebraMap ℤ ℚ) G) = 0)
    (ha : a ≤ B) (hHZ : (H : ℤ) ≤ Z) (hW : W ≠ 0) (hrs : 0 < max |r| |s|)
    (hz : Z * W = ∑ i ∈ Finset.range (a+1), N i * r^i * s^(a-i))
    (hn : ∀ i ≤ a, |(N i : ℝ)| ≤ Real.exp ((B : ℝ)^47 * L (Real.log H))) :
    H < tower 216 := by
  by_contra! hbig
  have hh := Real.log_natCast_nonneg H
  have hH := (tower_pos 216).trans_le hbig
  have hZ : 0 < Z := lt_of_lt_of_le (by exact_mod_cast hH) hHZ
  have h := thueReturn mit N (by decide : 1 ≤ B) (lambda_one hh) hdeg hG hc hp
    ha hZ hW hrs hz hn
  have hlog : Real.log H ≤ Real.log Z :=
    Real.log_le_log (Nat.cast_pos.mpr hH) (by exact_mod_cast hHZ)
  exact (absorb (log_window hbig)).not_ge (hlog.trans (h.trans (toMajorant hh)))

#print axioms thueWindow
end Buchi.S3.Thue
