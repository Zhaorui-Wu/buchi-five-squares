import VanishingTestsValues
import SignedRows

open MvPolynomial Buchi.S7 BuchiS8
namespace Buchi.S11
noncomputable section
open Tests Source06
variable {ι : Type} (labels : ι → ℤ) (pairs : Fin 10 → MvPolynomial ι ℤ)
    (x y t : ι) (weights : ι → ℝ) (γ : ℕ → ℝ) (h W : ℝ)
local notation "L" => (16 * (M₁ : ℝ))
local notation "rowsP" => (paperRows pairs t x y (decide (labels x * labels y < 0)))
local notation "powers" => (paperPowers divisorOrder)
local notation "Q₀" => Numeric.F primeK

/-- All three tests in the exact form consumed by PrimeInputs. The first
uses the ten integer values, not their particular polynomial presentation. -/
theorem vanishing_tests (hh : 0 < h)
    (hw : ∀ i, weights i = intLogHeight (labels i) / h)
    (hx : weights x ≤ 2) (hy : weights y ≤ 2)
    (axis : 1 ≤ weights x ∨ 1 ≤ weights y)
    (ht : 8/9 ≤ weights t) (ht' : weights t ≤ 2)
    (hX : 0 < labels x) (hY : labels y ≠ 0) (hT : 0 < labels t)
    (hpos : ∀ f, 0 < eval labels (pairs f))
    (hcop : Pairwise (fun i j => IsCoprime (eval labels (pairs i)) (eval labels (pairs j))))
    (hsize : ∀ f, (eval labels (pairs f) : ℝ) ≤ Real.exp (2*h))
    (hW : W = ∑ f, intLogHeight (eval labels (pairs f)) / h) (hW₀ : 3 ≤ W)
    (hγ₁ : γ 0 = ((divisorOrder:ℝ)*W - 1) / L)
    (hγ₂ : γ 1 = ((N₀ : ℝ)*(weights t-(invC:ℝ)⁻¹)+4*(R:ℝ)^2) / L)
    (hγ₃ : γ 2 = (lastK*(weights x + weights y)-1) / L)
    (hchar : ∀ j < 3, ∀ f, CharZeroCondition primeK Q₀ (L*h) (rowsP j f)) :
    ∀ j < 3,
    (∀ f, CharZeroCondition primeK Q₀ (L*h) (rowsP j f) ∧ powers j f ≤ primeK ∧
      0 < eval labels (rowsP j f) ∧ intLogHeight (eval labels (rowsP j f)) ≤ L*h / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval labels (rowsP j f)) (eval labels (rowsP j f'))) ∧
    0 ≤ γ j ∧ γ j + 1 / (primeK : ℝ) ≤
      ∑ f, powers j f * (intLogHeight (eval labels (rowsP j f)) / (L*h)) := by
  intro j hj
  suffices hp : Pass h (fun f => eval labels (rowsP j f)) (powers j) (γ j) from
    ⟨fun f => ⟨hchar j hj f,hp.1 f⟩,hp.2⟩
  interval_cases j
  · rw [hγ₁]
    exact Tests.first h W hh _ hpos hcop hsize hW hW₀
  · simp only [hγ₂,paperRows,apply_ite,eval_X,map_one]
    have hb := moment _ ht ht'
    refine padded _ hh _ _ _ hT power_bounds.2.2.1 ?_ hb.1 ?_
    · rw [← hw]
      exact ht'.trans (by norm_num)
    · rw [← hw]
      exact hb.2
  · simp only [hγ₃,paperRows,apply_ite,eval_X,map_one,map_neg,map_mul]
    obtain ⟨hu,he⟩ := log_signed (labels x) (labels y) hX hY
    have hw' (i : ι) : 0 ≤ weights i := by
      rw [hw]
      exact div_nonneg (log_nonneg _) hh.le
    have ha : 1 ≤ weights x + weights y := by
      rcases axis with hx'|hy'
      · exact hx'.trans (le_add_of_nonneg_right (hw' y))
      · exact hy'.trans (le_add_of_nonneg_left (hw' x))
    have hK : (1:ℝ) ≤ lastK := by exact_mod_cast power_bounds.2.2.2.1
    refine padded _ hh _ _ _ hu power_bounds.2.2.2.2.1 ?_ ?_ ?_
    · rw [he,add_div,← hw,← hw]
      linarith only [hx,hy]
    · exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hK ha)
    · rw [he,add_div,← hw,← hw,sub_add_cancel]

#print axioms vanishing_tests
end
end Buchi.S11
