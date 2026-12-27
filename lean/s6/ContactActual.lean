import FirstActual
import SecondProjection
import LatticeMarks
import TailSlack
import TailActual
import MeanActual
import FirstRows

open MvPolynomial
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open Buchi.S9 Buchi.S10 Buchi.S6.Lattice
namespace Buchi.S6
noncomputable section
local notation "A₉" => BuchiS8.A

/-- The section 6 witness on the original variables. Neither row ranks nor
lattice estimates are hypotheses: both are proved for the two actual tests. -/
theorem contact_actual (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 4 < p) :
    ∃ f : MvPolynomial XY k, f ≠ 0 ∧
      ExpCardCondition (baseWeight p) f (2*A₉*p^21) ∧
      ExpCardCondition (energy p) f (43*A₉*p^21/27) ∧
      (∀ u ∈ (rename slotEquiv f).support,
        1000*27*Finsupp.weight (secondEnergy p) u ≤ 824*43*A₉*p^21) ∧
      (∀ i, lowTest k p i f = 0) ∧ ∀ i, squareTest k p i f = 0 :=
  contact_exists p (lowTest k p) (squareTest k p) (lowCount p) (savedCount p)
    (costCount p) (fun i => lowTest_rank p i (lowChange_mem k p i))
    (fun i => FirstRows.bound k p hp i (first_rows k p hp i))
    (fun i => SecondRows.bound k p hp i (secondRows_actual k p hp i))
    (Tail.gap_reduced p (Mean.actual_mean p) (Tail.actual p))

#print axioms contact_actual
end
end Buchi.S6
