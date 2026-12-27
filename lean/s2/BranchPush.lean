import BranchLinear
import FourPlaneLanding

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
open scoped Classical
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

/-- Reduction to a single coordinate-ring section per signed window. -/
theorem BranchList.to_planePush (h : BranchList b T P)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2)
    (hc : LandingCut P) : PlanePush P (RingHom.id AA) :=
  h.planePush hs hn <| planeSections_of_landing <| landing_of_cut h.totals.2
    (h.minorBound hs hn) (fun n => by obtain ⟨_,_,hw,_⟩ := h.expansion n; exact hw) hc

#print axioms BranchList.to_planePush
end
end Buchi.S2
