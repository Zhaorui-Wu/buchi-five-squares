import BranchMinor

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
  {P : ↥T → FourBranch AA}

/-- Smallest divisor supporting the three difference coordinates. -/
def planeDivisor (b : Fin 5 → D) (a c d e : Mark) : Dv AA D :=
  -(natDegreeBound AA (markValue b c - markValue b a) ⊓
    natDegreeBound AA (markValue b d - markValue b a) ⊓
    natDegreeBound AA (markValue b e - markValue b a))

theorem planeDivisor_apply (b : Fin 5 → D) (a c d e : Mark)
    (p : valuationSubringInProof AA D) :
    planeDivisor b a c d e p =
      -min (min (p.valuationIdentity (markValue b c - markValue b a))
        (p.valuationIdentity (markValue b d - markValue b a)))
        (p.valuationIdentity (markValue b e - markValue b a)) := by
  simp only [planeDivisor,Finsupp.neg_apply,Finsupp.inf_apply,valuationIdentityIdentity_3]

theorem BranchList.planeDivisor_contact (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1) (p : ↥T) :
    planeDivisor b a c d e p.val = mult P p - contact P a c d e p := by
  have hm : mult P p = branchDivisor b p.val := by
    obtain ⟨_,_,_,he,_⟩ := h.expansion p
    exact he
  have hc := (h.expansion p).dist_eq a c hac
  have hd := (h.expansion p).dist_eq a d had
  have he := (h.expansion p).dist_eq a e hae
  rw [planeDivisor_apply,hm]
  unfold contact quad tri
  omega

omit [submoduleInProof_4 AA D] in
theorem BranchList.planeDivisor_support (h : BranchList b T P) (a c d e : Mark) :
    (planeDivisor b a c d e).support ⊆ T := by
  intro p hp
  by_contra hn
  have hz (j : Mark) : natDegreeBound AA (markValue b j - markValue b a) p = 0 :=
    Finsupp.notMem_support_iff.mp (fun hm => hn (h.contacts j a hm))
  apply Finsupp.mem_support_iff.mp hp
  simp [planeDivisor,Finsupp.neg_apply,Finsupp.inf_apply,hz]

theorem BranchList.planeDivisor_degree (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1) :
    (planeDivisor b a c d e).degree = degree P - ∑ i, contact P a c d e i := by
  rw [← branch_degree_support _ (h.planeDivisor_support a c d e)]
  simp only [h.planeDivisor_contact a c d e hac had hae,Finset.sum_sub_distrib,degree]

theorem BranchList.planeDivisor_pos (h : BranchList b T P) (a c d e : Mark)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hae : a.1 ≠ e.1)
    (hcd : c.1 ≠ d.1) (hce : c.1 ≠ e.1) (hde : d.1 ≠ e.1)
    (hp : 0 < degree P) : 0 < (planeDivisor b a c d e).degree := by
  have hh := total_score P h.totals.2 a c d e hac had hae hcd hce hde
  have hle : 3 * (∑ i, contact P a c d e i) ≤ 2 * degree P := by
    rw [← hh,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by unfold contact score; omega)
  rw [h.planeDivisor_degree a c d e hac had hae]
  omega

#print axioms BranchList.planeDivisor_degree
#print axioms BranchList.planeDivisor_pos
end
end Buchi.S2
