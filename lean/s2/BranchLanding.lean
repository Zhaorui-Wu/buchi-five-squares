import BranchPencilAway
import BranchRRTrimMatch
import BranchRRLocal
import FourPencilCut
import BranchPush

/-! Assemble the auxiliary curve, the determinant and the total contact
estimate. The simultaneous estimate uses all branches at the same
geometric point, not merely the order along a chosen one. -/

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
open scoped Classical
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [CharZero D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

theorem BranchList.windowCut (h : BranchList b T P)
    (hq : MinorBound P) (hp : 0 < degree P)
    (r : FourKind) (a c d e : Mark) (hw : FourWindow r a.1 c.1 d.1 e.1)
    (hnz : ∀ i, mult P i ≠ 0 → residue P i e.1 ≠ 0) :
    PlaneCut P a c d e (planePoint P r a c d e) (fourExtend AA r r.signPoint) := by
  have hj : 1 < r.j := by cases r <;> decide
  have hk : r.j < r.last := by cases r <;> decide
  have hac : a.1 ≠ c.1 := by rcases hw with h|h <;> omega
  have had : a.1 ≠ d.1 := by rcases hw with h|h <;> omega
  have hae : a.1 ≠ e.1 := by rcases hw with h|h <;> omega
  have hcd : c.1 ≠ d.1 := by rcases hw with h|h <;> omega
  have hce : c.1 ≠ e.1 := by rcases hw with h|h <;> omega
  have hde : d.1 ≠ e.1 := by rcases hw with h|h <;> omega
  obtain ⟨t,U,w,A,B,hs,hg,hf,hh,hd,hu,he,ha⟩ := h.pencil_away r a c d e hw hp
  have hS := h.planeDivisor_pos a c d e hac had hae hcd hce hde hp
  refine pencil_cut P h.totals.2 hq (fun i => by obtain ⟨_,_,hw',_⟩ := h.expansion i; exact hw')
    r a c d e hw hnz t (rrMatrix A B).det ?_ ha ?_
  · rw [← h.planeDivisor_degree a c d e hac had hae]
    exact rrMatrix_hom A B
  have hr := rr_local (h := markValue b e - markValue b a) hf hg hs hS hd hu w A B he
  obtain ⟨hm,hn⟩ := rrPencil_mem hf hg hs
  intro x y z I inst hv
  exact h.rrVan a c d e hac had hae t hm hn hh x y z (rrMatrix A B).det hr I hv

theorem BranchList.landingCut (h : BranchList b T P)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2)
    (hp : 0 < degree P) : LandingCut P := by
  intro r i j k l hw hnz s t u v
  exact h.windowCut (h.minorBound hs hn) hp r (i,s) (j,t) (k,u) (l,v) hw hnz

theorem BranchList.completedPush (h : BranchList b T P)
    (hs : ∀ i : Fin 5, b i ^ 2 = b 0 ^ 2 +
      (i.val : D)*(b 1 ^ 2 - b 0 ^ 2 - 1) + (i.val : D)^2)
    (hn : ¬ ∃ a : D, ∀ i : Fin 5, b i^2 = (a+i.val)^2)
    (hp : 0 < degree P) : PlanePush P (RingHom.id AA) :=
  h.to_planePush hs hn (h.landingCut hs hn hp)

#print axioms BranchList.landingCut
#print axioms BranchList.completedPush
end
end Buchi.S2
