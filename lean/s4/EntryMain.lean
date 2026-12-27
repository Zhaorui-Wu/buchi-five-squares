import EntryBound
import JetGrowth

open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

/-- A finite list of independent scalar height inequalities. No common
Eisenstein divisor or geometric progression of absolute values is required. -/
def FiniteEntries : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E] (K : Type) [Field K]
    [NumberField K] [Algebra E K] (n : ℕ) (p : Fin n → Polynomial E) (b : Row K),
    0 < n → n ≤ B → (∀ i, (p i).natDegree ≤ n-i.val) →
    (planeGram p).det ≠ 0 → 0 < b.e → b.e ≤ B → b.order ≤ 6*B^3 →
    (∀ α, b.origin = some α → Polynomial.aeval α (planeGram p).det = 0) →
    b.LocalEquation p → b.EntryBound p

def PositiveEntries : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E] (K : Type) [Field K]
    [NumberField K] [Algebra E K] (n : ℕ) (p : Fin n → Polynomial E) (b : Row K),
    0 < n → n ≤ B → (∀ i, (p i).natDegree ≤ n-i.val) →
    (planeGram p).det ≠ 0 → 0 < b.e → b.e ≤ B → b.order ≤ 6*B^3 →
    (∀ α, b.origin = some α → Polynomial.aeval α (planeGram p).det = 0) →
    b.LocalEquation p → 0 < localDegree p b.origin →
    (∃ i, 0 < i ∧ i ≤ b.order ∧ PowerSeries.coeff i b.ordinate ≠ 0) → b.EntryBound p

theorem PositiveEntries.finite (g : PositiveEntries) : FiniteEntries := by
  intro E _ K _ _ _ n p b hn hB hdeg hδ he he' hk hα h
  have hd' := (localDegree_le p b.origin hdeg).trans hB
  by_cases hd : localDegree p b.origin = 0
  · exact (h.puiseux_zero hn he hd).entries hn hB hd' he he' hk
  by_cases hz : ∀ i, 0 < i → i ≤ b.order → PowerSeries.coeff i b.ordinate = 0
  · exact (h.flat hn he hz).entries hn hB hd' he he' hk
  push Not at hz
  exact g E K n p b hn hB hdeg hδ he he' hk hα h (Nat.pos_of_ne_zero hd) hz

theorem FiniteEisenstein.entries (g : FiniteEisenstein) : FiniteEntries := by
  intro E _ K _ _ _ n p b hn hB hdeg hδ he he' hk hα h
  exact (g E K n p b hn hB hdeg hδ he he' hk hα h).entries hn hB
    ((localDegree_le p b.origin hdeg).trans hB) he he' hk

#print axioms PositiveEntries.finite
#print axioms FiniteEisenstein.entries
end
end Buchi.S4
