import MeanDefs

namespace Buchi.S6.Mean

/-- The rounding shell barely changes the total number of lattice points.
Clear factorials, using integers for the fixed power estimate. -/
private theorem scaled_card {n m k d e : ℕ} (hd : 0 < d)
    (h : d * (m+k) ≤ (d+1)*n) (hc : e * (d+1)^k ≤ (e+1) * d^k) :
    e * (m+k).choose k ≤ (e+1) * (n+k).choose k := by
  have hp : n^k ≤ (n+k).descFactorial k :=
    (Nat.pow_le_pow_left (by omega : n ≤ n+k+1-k) k).trans
      ((n+k).pow_sub_le_descFactorial k)
  apply (Nat.mul_le_mul_left_iff (Nat.factorial_pos k)).mp
  apply (Nat.mul_le_mul_left_iff (pow_pos hd k)).mp
  calc
    _ = e * (d^k * (m+k).descFactorial k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ac_rfl
    _ ≤ e * (d^k * (m+k)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((m+k).descFactorial_le_pow k))
    _ ≤ e * (((d+1)*n)^k) := by
      rw [← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (e * (d+1)^k) * n^k := by rw [mul_pow, mul_assoc]
    _ ≤ ((e+1) * d^k) * (n+k).descFactorial k := Nat.mul_le_mul hc hp
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl

theorem card_ratio {n m : ℕ} (hn : 10^50 ≤ n) (hm : n ≤ m) (hs : 10^45 * (m-n) ≤ n) :
    ((m+42).choose 42 : ℝ) ≤ (1+1/10^20) * ((n+42).choose 42 : ℝ) := by
  have h : (10:ℝ)^20 * ((m+42).choose 42 : ℝ) ≤ (10^20+1) * ((n+42).choose 42 : ℝ) := by
    exact_mod_cast (scaled_card (n := n) (m := m) (k := 42) (d := 10^24) (e := 10^20)
      (by decide) (by omega) (by decide +kernel))
  linarith only [h]

/-- Compare the weighted box count to its expected proportion before
cancelling the positive multiplicity K. -/
theorem sandwich {a b A B K c : ℝ} (ha : 0 < a) (hab : b ≤ (1+1/10^20)*a)
    (haA : a ≤ A*K) (hAb : A*K ≤ b) (hk : 0 < K) (hc : |c| ≤ 2)
    (hl : (c-1/10^18)*a ≤ B*K) (hu : B*K ≤ (c+1/10^18)*b) :
    |B-A*c| ≤ A/10^16 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (sub_nonneg.mpr haA)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (sub_nonneg.mpr hAb)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ hk
    linarith only [ha, hab, haA, hAb, hl, h₁]
  · apply le_of_mul_le_mul_right _ hk
    linarith only [ha, hab, haA, hAb, hu, h₂]

#print axioms card_ratio
#print axioms sandwich
end Buchi.S6.Mean
