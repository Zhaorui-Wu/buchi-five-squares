import InputContradiction
import ShiftBudget
open Buchi.S4.Window
open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06 MvPolynomial
namespace Buchi.S5.Input
noncomputable section
local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

def CleanShift (Y : Roots) (h : ℝ) (i : ℕ) : Prop :=
  ∀ b : Slot → ℤ, (∀ j, |(b j:ℝ)| ≤ Real.exp (4*c₀*h)) →
    T Y - (i:ℤ) ∣ ∑ j, b j*S Y^j.val → ∀ j,b j = 0

theorem clean_excludes (hp : PrimeBudget) {Y : Roots} {H : ℕ} (hY : RootBounds Y H)
    (hT : T Y ≠ 4) (hH : tower 216 ≤ H) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 24*M)
    (hs : CleanShift Y (Real.log H) i) : False := by
  obtain ⟨ha,hb,hc⟩ := shift_budget hY hT hH i hi hi'
  obtain ⟨m⟩ := input_moment Y (Real.log H) i (T Y - (i:ℤ)) rfl hY.log_pos
    ha hb hc hs (hmargin hH) (fun hl hw z a h => moment_approx hl hw z a h)
  exact witness_excludes hp hY (tower_budget hH) (log_twelve hH) (log_divisor_order hH) m

#print axioms clean_excludes
end
end Buchi.S5.Input
