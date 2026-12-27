import AbcInequalityRationals

/-! §3, cubic branch. The only abc input is the natural inequality at 1/11
from the Project 11 public statement. -/

namespace Buchi.S3.Cubic
open AbcInequalityRationals.AbcStatement

private theorem primitive {K : ℝ} (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    {a b c W M : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = c)
    (hg : a.gcd b ≤ M) (hw : 0 < W) (hd : a*b*c ∣ W^3) :
    (c : ℝ)^11 ≤ K^11 * (M : ℝ)^11 * (W : ℝ)^12 := by
  obtain ⟨p,q,hpq,ea,eb⟩ := Nat.exists_coprime a b
  have hp : 0 < p := Nat.pos_of_ne_zero fun e => by simp [e] at ea; omega
  have hq : 0 < q := Nat.pos_of_ne_zero fun e => by simp [e] at eb; omega
  have ec : c = (p+q) * a.gcd b := by rw [add_mul, ← ea, ← eb, hs]
  have hd' : p*q*(p+q) ∣ W^3 := dvd_trans
    (mul_dvd_mul (mul_dvd_mul ⟨_,ea⟩ ⟨_,eb⟩) ⟨_,ec⟩) hd
  have hr : naturalRadical (p*q*(p+q)) ≤ W := by
    apply Nat.le_of_dvd hw
    apply (Nat.prod_primeFactors_dvd_iff hw.ne').mpr
    simpa only [Nat.primeFactors_pow W (by decide : 3 ≠ 0)] using
      Nat.primeFactors_mono hd' (pow_ne_zero 3 hw.ne')
  have ha' := abc p q (p+q) hp hq hpq rfl
  have hc : (↑(p+q) : ℝ)^11 ≤ K^11 * (W : ℝ)^12 := by
    have hi := pow_le_pow_left₀ (by positivity) ha' 11
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (1 + 1 / 11 : ℝ) * ↑(11 : ℕ) = ↑(12 : ℕ) by norm_num,
      Real.rpow_natCast] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hr) _) (by positivity))
  calc
    (c : ℝ)^11 = (↑(p+q) : ℝ)^11 * (↑(a.gcd b) : ℝ)^11 := by
      rw [ec, Nat.cast_mul, mul_pow]
    _ ≤ K^11 * (W : ℝ)^12 * (M : ℝ)^11 := by
      exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hg) _)
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem orderedBound {K : ℝ} (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    {a b c X Y M : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = c)
    (hm : 0 < M) (hm' : M = a ∨ M = b ∨ M = c)
    (hx : 0 < X) (hy : 0 < Y) (hx' : X^3 ≤ c) (hy' : Y^2 ≤ c)
    (hprod : a*b*c = X^3 * Y^2 * M) :
    (c : ℝ) ≤ K^11 * (M : ℝ)^23 := by
  have hd : a*b*c ∣ (X*Y*M)^3 := by
    rw [hprod, mul_pow, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul dvd_rfl (pow_dvd_pow Y (by decide : 2 ≤ 3)))
      (dvd_pow_self M (by decide))
  have hg : a.gcd b ≤ M := by
    apply Nat.le_of_dvd hm
    rcases hm' with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
    · rw [← hs]
      exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h := primitive hK abc ha hb hs hg (by positivity) hd
  have hxR : (X : ℝ)^3 ≤ c := by exact_mod_cast hx'
  have hyR : (Y : ℝ)^2 ≤ c := by exact_mod_cast hy'
  have hc : 0 < c := by omega
  apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ)^10 by positivity)
  calc
    (c : ℝ) * (c : ℝ)^10 = (c : ℝ)^11 := by ring
    _ ≤ _ := h
    _ = K^11 * (M : ℝ)^23 * (((X : ℝ)^3)^4 * ((Y : ℝ)^2)^6) := by
      push_cast
      ring
    _ ≤ K^11 * (M : ℝ)^23 * ((c : ℝ)^4 * (c : ℝ)^6) := by
      gcongr
    _ = _ := by ring

private theorem natBound {K : ℝ} (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    {X Y M : ℕ} (hm : 0 < M)
    (he : Y^2 + M = X^3 ∨ X^3 + M = Y^2 ∨ X^3 + Y^2 = M) :
    (↑(max (max (X^3) (Y^2)) M) : ℝ) ≤ K^11 * (M : ℝ)^23 := by
  by_cases h : X = 0 ∨ Y = 0
  · have heq : max (max (X^3) (Y^2)) M = M := by
      rcases h with rfl | rfl <;> norm_num at * <;> omega
    rw [heq]
    have hM : 1 ≤ (M : ℝ) := by exact_mod_cast hm
    exact (le_self_pow₀ hM (by decide : 23 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK))
  push Not at h
  obtain ⟨hx,hy⟩ := h
  have hx' := Nat.pos_of_ne_zero hx
  have hy' := Nat.pos_of_ne_zero hy
  rcases he with e | e | e
  · rw [show max (max (X^3) (Y^2)) M = X^3 by omega]
    exact orderedBound hK abc (by positivity) hm e hm (.inr (.inl rfl))
      hx' hy' le_rfl (by omega) (by ring)
  · rw [show max (max (X^3) (Y^2)) M = Y^2 by omega]
    exact orderedBound hK abc (by positivity) hm e hm (.inr (.inl rfl))
      hx' hy' (by omega) le_rfl (by ring)
  · rw [show max (max (X^3) (Y^2)) M = M by omega]
    exact orderedBound hK abc (by positivity) (by positivity) e hm (.inr (.inr rfl))
      hx' hy' (by omega) (by omega) rfl

/-- The full three-term estimate in §3, including zero terms. -/
theorem abcMax {K : ℝ} (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    {x y m : ℤ} (hm : m ≠ 0) (he : x^3 - y^2 = m) :
    max (max (|(x : ℝ)|^3) (|(y : ℝ)|^2)) |(m : ℝ)| ≤ K^11 * |(m : ℝ)|^23 := by
  have e : y.natAbs^2 + m.natAbs = x.natAbs^3 ∨
      x.natAbs^3 + m.natAbs = y.natAbs^2 ∨ x.natAbs^3 + y.natAbs^2 = m.natAbs := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow]
    have hy := sq_nonneg y
    omega
  have h := natBound hK abc (Int.natAbs_pos.mpr hm) e
  have castAbs (v : ℤ) : (v.natAbs : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simpa only [Nat.cast_max, Nat.cast_pow, castAbs] using h

theorem abcBound {K : ℝ} (hK : 1 ≤ K) (abc : NaturalInequalityAt (1/11) K)
    {x y m : ℤ} (hm : m ≠ 0) (he : x^3 - y^2 = m) :
    |(x : ℝ)| ≤ K^11 * |(m : ℝ)|^23 := by
  have hx : |(x : ℝ)| ≤ |(x : ℝ)|^3 := by
    by_cases h : x = 0
    · simp [h]
    apply le_self_pow₀ _ (by decide)
    have h1 : (1 : ℤ) ≤ |x| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Int.natAbs_pos.mpr h
    exact_mod_cast h1
  exact hx.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (abcMax hK abc hm he)))

#print axioms abcBound
end Buchi.S3.Cubic
