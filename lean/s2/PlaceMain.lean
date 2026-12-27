import BranchRoot
import BranchRank
import LocalMain

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S5 Buchi.S4 Buchi.S4.Window
open scoped Classical
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}

/-- Remaining geometric tasks on an actual normalization. The model, the
finite set of places, all local uniformizers, the total multiplicities,
the complete orbit and the image of each boundary branch are derived. -/
def GlobalBoundary (a : Fin 5 → E) (Y : Roots) (H : ℕ) : Prop :=
  ∀ (D : Type) [Field D] [CharZero D] [Algebra AA D] [submoduleInProof_4 AA D]
    (b : Fin 5 → D), (∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0) →
    adjoin AA (Set.range b) = ⊤ →
    ∀ (T : Finset (valuationSubringInProof AA D)) (P : ↥T → FourBranch AA),
      BranchList b T P → (∃ y, GaloisRows P y) ∧ FourBranch.PlanePush P (RingHom.id AA) ∧
      ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental ℤ (a i) →
        (∀ p, boundaryRows P p i ≠ 0) →
        let K := ℚ⟮a i⟯
        ∀ t : ℕ, 1 ≤ t → t ≤ U (16*M) → K⟮Z t (restrictCoords K a)⟯ = ⊤ →
          BoundaryGood t (boundaryRows P) i →
          ∀ F : Binary, Projected a Y H i t F →
            HitsProjection (BoundaryFactors.top F) (X 0) (X 1) (boundaryRows P) i t

theorem CurveRoom.from_model (c : CurveRoom a Y H) (hn : ¬ NatConsecutive Y)
    (f : GlobalBoundary a Y H) : ActualBoundary a Y H := by
  obtain ⟨D,_,_,_,b,he,hg⟩ := c.branch_model
  let : submoduleInProof_4 AA D :=
    c.branch_function he (fun i hi ht => (c.branch_rank he hg i hi ht).1)
  obtain ⟨T,P,h,⟨q⟩,hd,hm⟩ := c.buildBranches hn he
  obtain ⟨⟨y,ho⟩,hp,hπ⟩ := f D b he hg T P h
  have hpos := branch_positive b (c.branch_trans he)
  obtain ⟨i,hi,hnz⟩ := h.chart hpos ho
  obtain ⟨ht,hd'⟩ := h.pole_rank i hnz hpos
  apply c.actualBoundary_of_hits q _ hm ho hp (h.specialized he)
  · intro j hj hx hw K t hl hu hgen hb F hF
    exact ⟨h.root q he hF,hπ j hj hx hw t hl hu hgen hb F hF⟩
  · rw [hd,hd']
    exact_mod_cast (c.branch_rank he hg i hi ht).2

def PlaceGeometry : Prop :=
  ∀ (Y : Roots) (H : ℕ), RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ (E : Type) [Field E] [CharZero E] (a : Fin 5 → E), CurveRoom a Y H →
      GlobalBoundary a Y H

theorem PlaceGeometry.branches (h : PlaceGeometry) : BranchGeometry := by
  intro Y H hY hn hh E _ _ a c
  exact c.from_model hn (h Y H hY hn hh E a c)

open Buchi.S11.Source06

theorem integer_height_of_places (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : PlaceGeometry) (sections : HigherSections) (jets : PositiveJets)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_finite hp abc mit boundary.branches sections.sections jets.finite z hz hne

#print axioms CurveRoom.from_model
#print axioms PlaceGeometry.branches
#print axioms integer_height_of_places
end
end Buchi.S2
