import MordellReturn

/-! The fixed constants of §2, the common majorant of §4.11, and its
absorption at the tower in §1. Use natural exponents throughout. -/
namespace Buchi.S4.Window
noncomputable section

def M : ℕ := 1500817361548655254536905144482021033383991463864258455627
def B : ℕ := 256 * M
def K : ℕ := 426000049896
def C : ℕ := 426000050684
def dy (n : ℕ) : ℝ := 2 ^ n
def c : ℝ := (dy C)⁻¹
def L (h : ℝ) : ℝ := (16 * (M : ℝ)) ^ 3 + 8 * dy 194 ^ 4 * (1 + 4 * c * h)
def tower (n : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ n : ℕ) : ℕ)

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity
theorem dy_mono {m n : ℕ} (h : m ≤ n) : dy m ≤ dy n :=
  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
theorem dy_mul (m n : ℕ) : dy m * dy n = dy (m+n) := (pow_add _ _ _).symm
theorem dy_pow (m n : ℕ) : dy m ^ n = dy (m*n) := (pow_mul _ _ _).symm
theorem dy_add (k : ℕ) : dy k + dy k = dy (k+1) := by
  rw [← dy_mul, show dy 1 = 2 by simp [dy], mul_two]

theorem tower_pos (n : ℕ) : 0 < tower n := by unfold tower; positivity
theorem log_tower (n : ℕ) : Real.log (tower n) = dy (2 ^ n) * Real.log 2 := by
  unfold tower dy
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem log_window {H : ℕ} (h : tower 216 ≤ H) :
    dy (2 ^ 216 - 1) ≤ Real.log H := by
  apply le_trans _ (Real.log_le_log (Nat.cast_pos.mpr (tower_pos 216)) (Nat.cast_le.mpr h))
  rw [log_tower, show 2 ^ 216 = (2 ^ 216 - 1) + 1 by decide, ← dy_mul,
    show dy 1 = 2 by simp [dy], mul_assoc]
  exact le_mul_of_one_le_right (dy_pos _).le (by linarith [Real.log_two_gt_d9])

theorem B_bound : (B : ℝ) ≤ dy 198 := by
  norm_num [B, M, dy]

theorem base_bound : 24000 * (B : ℝ) ≤ dy 213 := by
  norm_num [B, M, dy]

theorem lambda_one {h : ℝ} (hh : 0 ≤ h) : 1 ≤ L h := by
  have hc : 0 < c := inv_pos.mpr (dy_pos C)
  exact le_add_of_le_of_nonneg (by norm_num [M]) (by positivity)

/-- Exact slope after multiplying the coefficient budget by 2^K. -/
theorem slope : 32 * dy 194 ^ 4 * c * dy K = 1 / 128 := by
  have ht : (128 : ℝ) * (32 * dy 194 ^ 4 * dy K) = dy C := by
    rw [show (128 : ℝ) = dy 7 by norm_num [dy], show (32 : ℝ) = dy 5 by norm_num [dy],
      dy_pow, dy_mul, dy_mul, dy_mul]
    rfl
  unfold c
  field_simp [(dy_pos C).ne']
  linarith only [ht]

theorem coefficient_part (h : ℝ) :
    dy K * L h ≤ dy (K + 780) + h / 128 := by
  have hm : (16 * (M : ℝ)) ^ 3 ≤ dy 779 := by
    apply (pow_le_pow_left₀ (by positivity) (show 16 * (M : ℝ) ≤ dy 194 by
      norm_num [dy,M]) 3).trans
    rw [dy_pow]
    exact dy_mono (by decide)
  have hs : (8 : ℝ) * dy 194 ^ 4 = dy 779 := by
    rw [show (8 : ℝ) = dy 3 by norm_num [dy], dy_pow, dy_mul]
  calc
    _ = dy K * ((16 * (M : ℝ)) ^ 3 + 8 * dy 194 ^ 4) +
        (32 * dy 194 ^ 4 * c * dy K) * h := by unfold L; ring
    _ ≤ dy K * (dy 779 + dy 779) + (1 / 128) * h := by
      rw [slope]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hm hs.le) (dy_pos _).le) _
    _ = _ := by rw [dy_add, dy_mul]; ring

def majorant (h : ℝ) : ℝ :=
  dy K * L h + (24000 * (B : ℝ)) ^ (4 * 10 ^ 16 : ℕ) +
    (15 * (B : ℝ)) ^ (4 * 10 ^ 16 + 10 : ℕ) + 12 * B * Real.log (tower 210)

private theorem spare {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : a ≤ dy 213)
    (hn : 213 * n ≤ 2 ^ 215) : a ^ n ≤ dy (2 ^ 215) := by
  apply (pow_le_pow_left₀ ha hb n).trans
  rw [dy_pow]
  exact dy_mono hn

theorem cubic_part : 12 * B * Real.log (tower 210) ≤ dy (2 ^ 215) := by
  have hb : 12 * (B : ℝ) ≤ dy 213 := le_trans (by gcongr; norm_num) base_bound
  rw [log_tower]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (dy_pos _).le
    (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])) (by positivity : 0 ≤ 12 * (B : ℝ))).trans
  apply (mul_le_mul_of_nonneg_right hb (dy_pos _).le).trans
  rw [dy_mul]
  exact dy_mono (by decide)

private theorem absorb_linear {t h : ℝ} (ht : 0 < t) (hb : 8 * t ≤ h) :
    t + h / 128 + t + t + t < h := by linarith

/-- All four summands of the actual §4.11 estimate fit simultaneously. -/
theorem absorb {h : ℝ} (hh : dy (2 ^ 216 - 1) ≤ h) : majorant h < h := by
  have ht : 8 * dy (2 ^ 215) ≤ h := by
    rw [show (8 : ℝ) = dy 3 by norm_num [dy], dy_mul]
    exact (dy_mono (by decide)).trans hh
  have h1 := (coefficient_part h).trans (add_le_add_left
    (dy_mono (by decide : K + 780 ≤ 2 ^ 215)) _)
  have h2 := spare (n := 4 * 10 ^ 16) (by positivity) base_bound (by decide)
  have h3 := spare (a := 15 * B) (n := 4 * 10 ^ 16 + 10) (by positivity)
    (le_trans (by gcongr; norm_num) base_bound) (by decide)
  apply lt_of_le_of_lt (add_le_add (add_le_add (add_le_add h1 h2) h3) cubic_part)
  exact absorb_linear (dy_pos _) ht

theorem mordell_coefficient {h : ℝ} {a : ℝ} {e : ℕ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (ha' : a ≤ dy 213) (he : e ≤ 250) :
    a ^ (2 * 10 ^ 9 : ℕ) * (1 + (B : ℝ) ^ e * L h) ≤ dy K * L h := by
  have hl := lambda_one hh
  have hl0 := le_trans zero_le_one hl
  have hB : (B : ℝ) ^ e ≤ dy (198 * e) :=
    (pow_le_pow_left₀ (by positivity) B_bound e).trans (dy_pow 198 e).le
  have hm : 1 ≤ dy (198 * e) * L h :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hl
  calc
    _ ≤ dy 213 ^ (2 * 10 ^ 9 : ℕ) *
          (dy (198 * e) * L h + dy (198 * e) * L h) :=
      mul_le_mul (pow_le_pow_left₀ ha ha' _) (add_le_add hm
        (mul_le_mul_of_nonneg_right hB hl0)) (by positivity) (pow_nonneg (dy_pos _).le _)
    _ ≤ _ := by
      rw [← add_mul, dy_add, dy_pow, ← mul_assoc, dy_mul]
      apply mul_le_mul_of_nonneg_right _ hl0
      apply dy_mono
      unfold K
      omega

theorem to_majorant {h : ℝ} {a : ℝ} {e : ℕ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (ha' : a ≤ 24000 * B) (he : e ≤ 250) :
    a ^ (2 * 10 ^ 9 : ℕ) * (1 + (B : ℝ) ^ e * L h) +
    a ^ (4 * 10 ^ 16 : ℕ) ≤ majorant h := by
  have ht : 0 ≤ Real.log (tower 210) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ tower 210 from tower_pos _))
  unfold majorant
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact add_le_add (mordell_coefficient hh ha (ha'.trans base_bound) he)
    (pow_le_pow_left₀ ha ha' _)

open MordellPlaneCurves.Arithmetic.PlaneModel MvPolynomial

/-- A single arithmetic return covers both the original model (1600,250)
and the two-radical alternative (32,93). The model is required only in
the putative large-window case; neither positivity of H nor λ ≥ 1 is assumed. -/
theorem windowBound (mit : MordellPlaneCurves.Statement) {H ξ e : ℕ} {w : ℚ}
    {G : MvPolynomial (Fin 2) ℤ} (he : e ≤ 250)
    (hdeg : G.totalDegree ≤ 1600 * B)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ (B : ℝ) ^ e * L (Real.log H))
    (hp : eval ![(ξ : ℚ), w] (map (algebraMap ℤ ℚ) G) = 0)
    (hξ : H ≤ ξ) : H < tower 216 := by
  by_contra! hbig
  have hl := log_window hbig
  have hH := (tower_pos 216).trans_le hbig
  have hr := integralModelReturn mit hdeg hG hc hp hH hξ
  have ha : 15 * (↑(1600 * B) : ℝ) ≤ 24000 * B := by push_cast; exact le_of_eq (by ring)
  have hm := to_majorant ((dy_pos _).le.trans hl) (by positivity) ha he
  exact (absorb hl).not_ge (hr.trans hm)

theorem twoRadicalBound (mit : MordellPlaneCurves.Statement) {H ξ : ℕ} {w : ℚ}
    {G : MvPolynomial (Fin 2) ℤ} (hdeg : G.totalDegree ≤ 32 * B)
    (hG : HasLargeHeight (map (algebraMap ℚ AlgebraicNumbers) (map (algebraMap ℤ ℚ) G)))
    (hc : coeffLogSup G ≤ (B : ℝ) ^ 93 * L (Real.log H))
    (hp : eval ![(ξ : ℚ), w] (map (algebraMap ℤ ℚ) G) = 0)
    (hξ : H ≤ ξ) : H < tower 216 :=
  windowBound mit (e := 93) (by decide)
    (hdeg.trans (Nat.mul_le_mul_right B (by decide))) hG hc hp hξ

#print axioms twoRadicalBound
end
end Buchi.S4.Window
