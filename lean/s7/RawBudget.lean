import RawCost
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Buchi.S11 Buchi.S6
namespace Buchi.S7
noncomputable section
variable {ι k : Type} [Field k] (p : ℕ) [Fact p.Prime] (q t : ι → ℕ) (w : ι → ℝ)
local notation "A₇" => BuchiS8.A
local notation "a₇" => Buchi.S10.a
local notation "b₇" => divisorOrder

def RawBudget (g : idealMvPowerSeries k (fun _ : ι => 22)) : Prop :=
  ∀ u ∈ g.support, slotMass p q u ≤ (4*A₇+6*a₇)*p^21 ∧ lowOrder p ≤ slotMass p t u

theorem raw_cap (r W h : ℝ) (h₀ : 0 ≤ r) (hr : r ≤ 1)
    (hw : 4 + r - 12/h ≤ W) (hl : 12*(b₇:ℝ)/h ≤ 1)
    (ht : ∀ i, w i + 2*(1-r)*(t i:ℝ) ≤ q i)
    (g : idealMvPowerSeries k (fun _ : ι => 22)) (hg : RawBudget p q t g) :
    actualCost p k 22 w g ≤ (b₇:ℝ)*W - 1 := by
  apply actualCost_le_iff.mpr
  constructor
  · have hm : (0:ℝ) ≤ (A₇:ℝ) := Nat.cast_nonneg _
    have ha : (0:ℝ) ≤ (a₇:ℝ) := Nat.cast_nonneg _
    linarith only [hm,ha,mul_nonneg h₀ hm,height_gap r W h hr hw hl]
  · intro u hu
    have hh := monomial_cap p q w t r W h hr hw hl ht u (hg u hu).1 (hg u hu).2
    exact (le_add_of_nonneg_right (by norm_num)).trans hh

#print axioms raw_cap
end
end Buchi.S7
