import BranchLocal
import BranchCurve
import BoundaryOrbitRoute

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial Buchi.S2.FourBranch Buchi.S3.Param Buchi.S5
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D}

structure BranchList (b : Fin 5 → D) (T : Finset (valuationSubringInProof AA D))
    (P : ↥T → FourBranch AA) : Prop where
  poles : (branchDivisor b).support ⊆ T
  contacts : ∀ d c : Mark, (natDegreeBound AA (markValue b d - markValue b c)).support ⊆ T
  expansion : ∀ p, BranchAt b p.val (P p)

theorem BranchList.totals {T : Finset (valuationSubringInProof AA D)}
    {P : ↥T → FourBranch AA} (h : BranchList b T P) :
    FourBranch.degree P = (branchDivisor b).degree ∧ Degree P (FourBranch.degree P) :=
  branch_principal _ _ h.poles h.contacts P
    (fun p => by obtain ⟨_,_,_,hm,_⟩ := h.expansion p; exact hm)
    (fun p => (h.expansion p).dist_eq)

variable [CharZero D]

theorem CurveRoom.buildBranches (c : CurveRoom a Y H)
    (hn : ¬ NatConsecutive Y)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0) :
    ∃ T : Finset (valuationSubringInProof AA D), ∃ P : ↥T → FourBranch AA,
      BranchList b T P ∧ Nonempty (BoundaryIndex P) ∧
      FourBranch.degree P = (branchDivisor b).degree ∧ Degree P (FourBranch.degree P) := by
  classical
  obtain ⟨hs,hn'⟩ := c.bs hn he
  obtain ⟨T,hS,hT⟩ := branch_support (branchDivisor b) b
  choose P hP using fun p : ↥T => branches_exist b hs hn' p.val
  have hlist : BranchList b T P := ⟨hS,hT,hP⟩
  obtain ⟨hd,hd'⟩ := hlist.totals
  refine ⟨T,P,hlist,?_,hd,hd'⟩
  have hp : 0 < FourBranch.degree P := hd.symm ▸ branch_positive b (c.branch_trans he)
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨p,hp⟩

#print axioms CurveRoom.buildBranches
end
end Buchi.S2
