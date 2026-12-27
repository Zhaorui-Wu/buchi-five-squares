import RungeRows
import BranchPush
import JetFiniteEntries
import EntryFrame

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S5 Buchi.S4 Buchi.S4.Window
open scoped Classical
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Gal" => AA ≃ₐ[ℚ] AA
open Buchi.S11.Source06

/-- Only the signed-window cutting function on the auxiliary cubic remains
on the geometric side.  No assumptions on boundary orbits or jets. -/
def CutGeometry : Prop :=
  ∀ (D : Type) [Field D] [CharZero D] [Algebra AA D] [submoduleInProof_4 AA D]
    (b : Fin 5 → D), adjoin AA (Set.range b) = ⊤ →
    (∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2) →
    (¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2) →
    ∀ (T : Finset (valuationSubringInProof AA D)) (P : ↥T → FourBranch AA),
      BranchList b T P → 0 < FourBranch.degree P → FourBranch.LandingCut P

theorem CutGeometry.places (cut : CutGeometry) (hr : RungeSlopes) : PlaceGeometry := by
  intro Y H hY hn hh E _ _ a c D _ _ _ _ b he hg T P h
  obtain ⟨hs,hn'⟩ := c.bs hn he
  have hp : 0 < FourBranch.degree P := by
    rw [h.totals.1]
    exact branch_positive b (c.branch_trans he)
  obtain ⟨p,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨⟨_,h.galois hr he hg c hY hh ⟨p,hm⟩⟩,
    h.to_planePush hs hn' (cut D b hg hs hn' T P h hp),
    fun _ _ ht hw _ _ _ gen _ _ hf => h.hits hh he hg hw ht gen hf⟩

theorem integer_height_of_cut (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (hr : RungeSlopes) (cut : CutGeometry) (sections : HigherSections)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_entries hp abc mit (cut.places hr).branches sections.sections
    finiteEntries z hz hne

#print axioms CutGeometry.places
#print axioms integer_height_of_cut
end
end Buchi.S2
