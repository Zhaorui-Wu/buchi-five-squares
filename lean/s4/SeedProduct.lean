import SeedProductControl
import SeedMatrix

/-! Coefficient heights for the seven columns of the cleared cubic identity. -/
open Polynomial NumberField Module MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers
variable {E : IntermediateField ℚ AA} [NumberField E] {n : ℕ} {l : ℝ}

theorem seedG_factor (p : Fin n → Polynomial E) (hn : n ≤ B)
    (hE : finrank ℚ E ≤ 24*B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l)) : SeedFactor (seedG p) l := by
  have hdet := traceDet (planeGram p) hE hn hl (gramEntry p hn hl hp)
  intro i j
  rw [seedG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  · rw [mul_one]
    exact hdet
  · rw [mul_zero]
    have hz := Controlled.zero (E := E) (k := B^4) (le_refl (0:ℝ))
    exact ⟨hz.1,fun r => (hz.height r).trans (by rw [zero_add]; positivity)⟩

theorem seedProduct (p N₂ N₃ : Fin n → Polynomial E)
    (hn : 0 < n) (hn' : n ≤ B) (hE : finrank ℚ E ≤ B) (hl : 1 ≤ l)
    (hp : ∀ i, Controlled (p i) 1 B ((B:ℝ)^2*l))
    (h₂ : NumeratorData N₂ l) (h₃ : NumeratorData N₃ l) :
    (∀ k i j r, absoluteLogHeight ((seedW p N₂ N₃ k i j).coeff r) ≤ (B:ℝ)^49*l) ∧
      ∀ i j r, absoluteLogHeight ((seedV p N₂ N₃ i j).coeff r) ≤ (B:ℝ)^49*l := by
  have hE' : finrank ℚ E ≤ 24*B := hE.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hM : SeedFactor (planeNumerator p N₂) l := numeratorEntry p N₂ hE' hn' hl hp h₂
  have hN : SeedFactor (planeNumerator p N₃) l := numeratorEntry p N₃ hE' hn' hl hp h₃
  have hG := seedG_factor p hn' hE' hl hp
  refine ⟨fun k => ?_,hN.triple hN hG hn hn' hE hl⟩
  fin_cases k
  · exact hM.triple hM hM hn hn' hE hl
  · exact hM.triple hN hG hn hn' hE hl
  · exact hM.triple hM hG hn hn' hE hl
  · exact hN.triple hG hG hn hn' hE hl
  · exact hM.triple hG hG hn hn' hE hl
  · exact hG.triple hG hG hn hn' hE hl

#print axioms seedProduct
end Buchi.S4.Window.NF
