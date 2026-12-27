import VanishingInput
import DivisorOrder

open Buchi.S7 BuchiS8
namespace Buchi.S11.Tests
noncomputable section

local notation "L" => (16 * (M₁ : ℝ))

theorem scale_ge : 16 ≤ L := by
  have hm : (1:ℝ) ≤ M₁ := by exact_mod_cast (by decide +kernel : 1 ≤ M₁)
  linarith only [hm]

theorem scale_pos : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) scale_ge

private theorem powers_nat (r b m k n u t : ℕ) (hl : 1 ≤ b) (hub : b ≤ r^100)
    (hur : 1 ≤ r^80) (hr : r^80 ≤ r^100) (hm : 16*m ≤ r^100)
    (hu : 0 < u) (hk : k = r^100*u) (ht : t = r^80*u)
    (hr' : 1 ≤ r) (hn : r + n ≤ k) :
    1 ≤ b ∧ b ≤ k ∧ divisorPower n r ≤ k ∧ 1 ≤ t ∧ t ≤ k ∧
    16 * (m:ℝ) ≤ k := by
  have hk' : r^100 ≤ k := hk ▸ Nat.le_mul_of_pos_right _ hu
  have hg : divisorPower n r ≤ n + 1 := Nat.add_le_add_right (Nat.sub_le _ _) _
  have hle : n + 1 ≤ r + n := by rw [Nat.add_comm]; exact Nat.add_le_add_right hr' _
  rw [ht]
  refine ⟨hl,hub.trans hk', hg.trans (hle.trans hn),
    hur.trans (Nat.le_mul_of_pos_right _ hu),?_,?_⟩
  · rw [hk]
    exact Nat.mul_le_mul_right _ hr
  · exact_mod_cast hm.trans hk'

theorem power_bounds :
    1 ≤ divisorOrder ∧ divisorOrder ≤ primeK ∧ g₀ ≤ primeK ∧
    1 ≤ lastK ∧ lastK ≤ primeK ∧ L ≤ (primeK : ℝ) :=
  powers_nat R divisorOrder M₁ primeK N₀ invC lastK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) invC_pos rfl rfl
    (by decide +kernel) (moment_caps.2.2.2.1.trans (Nat.div_le_self primeK 2))

private theorem two_le_pow (u t : ℕ) (ht : 0 < t) (hu : u = 2^t) : (2:ℝ) ≤ u := by
  have hw : 2 ≤ u := by
    rw [hu]
    exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) ht)
  exact_mod_cast hw

theorem slack {a b : ℝ} (h : a + 1 ≤ b) :
    a / L + 1 / (primeK : ℝ) ≤ b / L := by
  have hK := power_bounds.2.2.2.2.2
  calc
    _ ≤ a / L + 1 / L := add_le_add_right (one_div_le_one_div_of_le scale_pos hK) _
    _ = (a+1) / L := (add_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right h scale_pos.le

private theorem moment_aux (r n g c w : ℝ) (hn : 0 ≤ n)
    (hc : c ≤ 1 / 2) (he : n*c = r^4) (hg : g = n - 2*r^2 + 1)
    (hr : 8*r^2 + 1 ≤ r^4) (hw : 8/9 ≤ w) (hw' : w ≤ 2) :
    0 ≤ n*(w-c)+4*r^2 ∧ n*(w-c)+4*r^2 + 1 ≤ g*w := by
  have h : 0 ≤ w-c := by linarith only [hc,hw]
  refine ⟨add_nonneg (mul_nonneg hn h) (by positivity),?_⟩
  rw [hg]
  linarith only [he,hr,hw,mul_le_mul_of_nonneg_left hw' (sq_nonneg r)]

theorem moment (w : ℝ) (hw : 8/9 ≤ w) (hw' : w ≤ 2) :
    0 ≤ (N₀:ℝ)*(w-(invC:ℝ)⁻¹)+4*(R:ℝ)^2 ∧
    (N₀:ℝ)*(w-(invC:ℝ)⁻¹)+4*(R:ℝ)^2 + 1 ≤ (g₀:ℝ)*w := by
  have hc := two_le_pow invC 426000050684 (by decide) invC_eq
  have hpos : (0:ℝ) < invC := by exact_mod_cast invC_pos
  have hsub : 2*R^2 ≤ N₀ := (show 2*R^2 ≤ R^4 by decide +kernel).trans
    (Nat.le_mul_of_pos_right _ invC_pos)
  refine moment_aux _ _ _ _ _ (by positivity) ?_ ?_ ?_ ?_ hw hw'
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hc
  · rw [N₀,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one]
  · rw [g₀,divisorPower,Nat.cast_add,Nat.cast_sub hsub]
    push_cast
    rfl
  · exact_mod_cast (by decide +kernel : 8*R^2+1 ≤ R^4)

#print axioms moment
end
end Buchi.S11.Tests
