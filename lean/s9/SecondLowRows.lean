import SecondPresentation
import VerticalBounded
import SecondJetDegree
import BaseRow

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section

variable {k E J : Type} [Field k] [Field E] [Algebra k E] (p : ℕ) [Fact p.Prime]
local notation "R₉" => BuchiS8.R
local notation "P₉" => p ^ 21

def secondFamily (s : Set (PairSlots k 21)) : Set (PairSlots k 21) :=
  mvDerived (verticalPairShift k p) (slotWeight p)
    (derived (xPairShift k p)
      (mvDerived (verticalPairShift k p) (slotWeight p) s (41 * P₉)) (P₉-1)) P₉

theorem second_vertical_row (c : k[X][X]) (f : (Slots k 21)[X])
    {s : Set (PairSlots k 21)} {d n : ℕ}
    (h : RowMod (pairScale k 21 p) s d (planeLift k p (curveStar P₉ c)) (slotLift k p f))
    (i : Vert →₀ ℕ) (hi : Finsupp.weight (slotWeight p) i ≤ n) :
    RowMod (pairScale k 21 p) (mvDerived (verticalPairShift k p) (slotWeight p) s n) d
      (planeLift k p (curveStar P₉ c)) (slotLift k p (secondVertical p i f)) := by
  change RowMod _ _ _ _ (secondEmbed k p (secondVertical p i f))
  rw [secondVertical_embed]
  exact vertical_row (verticalPairShift k p)
    (vertical_coeff_degree _ (verticalPair_comm k p)) (verticalPair_plane k p _) h i hi

variable {p} [Fintype J] [CharP k p]
    {x v : E} {G : (Slots k 21)[X]} {jets : SecondJetInput p x v G J}
    {c : k[X][X]} {s : Set (PairSlots k 21)}

/-- Keep the entire polynomial error through the three successive extractions. -/
theorem SecondPresentation.low_rows (a : SecondPresentation p c jets) {d : ℕ}
    (h : RowMod (pairScale k 21 p) s d (planeLift k p (curveStar P₉ c)) (slotLift k p G))
    (i : a.I) :
    RowMod (pairScale k 21 p) (secondFamily p s) d (planeLift k p (curveStar P₉ c))
      (slotLift k p (flattenSecond k (a.U i))) := by
  obtain ⟨j,β,hβ,he⟩ := a.low i
  rw [he]
  have h₁ := second_vertical_row p c G h (jets.I j) (jets.hI j)
  have h₂ := second_base_row p c _ (jets.hj j) h₁
  exact second_vertical_row p c (jets.lift j) h₂ β hβ

#print axioms SecondPresentation.low_rows
end
end Buchi.S9
