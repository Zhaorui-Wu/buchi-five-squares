import InputWeights
import InputChar
import InputPairs
import InputExclude
import VanishingTests
open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

variable {Y : Roots} {H : ℕ} (m : Witness Y (Real.log H)) (d : Fin 10 → Fin 5 → ℕ)
local notation "hh" => Real.log H
local notation "V" => (values m d)
local notation "wt" => (weights m d)
local notation "W" => (pairWeight d hh)

def caps : ℕ → ℝ
  | 0 => ((divisorOrder:ℝ)*W - 1) / scale
  | 1 => ((N₀:ℝ)*(wt t - c₀)+4*(BuchiS8.R:ℝ)^2) / scale
  | 2 => ((lastK:ℝ)*(wt x + wt y)-1) / scale
  | _ => 0

theorem data_ready (hY : RootBounds Y H) (hd : PairFactors Y d)
    (hb : (Numeric.F primeK : ℝ) ≤ hh) (hl : 12 ≤ hh) :
    PrimeInputs (scale * hh) V (equations m.shift)
      (paperRows pairs t x y (decide (V x * V y < 0)))
      (paperPowers divisorOrder) wt (caps m d) (exclusion V x y t v root) := by
  have hs : 1 ≤ scale := by
    have ha : (1:ℝ) ≤ M₁ := by exact_mod_cast (by decide +kernel : 1 ≤ M₁)
    linarith only [ha]
  obtain ⟨hn,he⟩ := exclude_ready m d hY
  refine ⟨cards.1, cards.2, hb.trans (le_mul_of_one_le_left hY.log_pos.le hs),
    ?_, equations_char m hb hY.log_pos, ?_, hn, he⟩
  · intro i
    change intLogHeight (V i) ≤ intLogHeight (V i) / hh / scale * (scale * hh)
    rw [← mul_assoc, div_mul_cancel₀ _ (by linarith only [hs] : scale ≠ 0),
        div_mul_cancel₀ _ hY.log_pos.ne']
  · exact vanishing_tests V pairs x y t wt (caps m d) hh W hY.log_pos (fun i => rfl)
      (weight_x hY m d) (weight_y hY m d) hY.axis m.large (weight_t hY m d)
      hY.T_pos hY.S_ne m.positive (tests_pos m d hd) (tests_coprime m d hd)
      (tests_size m d hY hd) (tests_sum m d hd) (tests_three d hY hd hl)
      rfl rfl rfl (rows_char _ hb hY.log_pos)

#print axioms data_ready
end
end Buchi.S5.Input
