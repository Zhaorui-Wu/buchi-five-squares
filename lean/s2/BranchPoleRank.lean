import BranchGeometryList

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2.FourBranch Buchi.S3.Param IntermediateField Module
noncomputable section
namespace Buchi.S2
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)} {P : ↥T → FourBranch AA}

omit [submoduleInProof_4 AA D] in
theorem BranchAt.pole_order {p : valuationSubringInProof AA D} {B : FourBranch AA}
    (h : BranchAt b p B) (i : Fin 5) (hi : (B.y i).constantCoeff ≠ 0) :
    p.valuationIdentity (b i) = -(branchDivisor b p) := by
  obtain ⟨ι,ho,hw,hm,hy⟩ := h
  have hz : B.y i ≠ 0 := fun e => hi (by rw [e,map_zero])
  have h0 : (B.y i).order = 0 :=
    not_not.mp (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not.mpr hi)
  obtain ⟨hd,hn⟩ := branch_distance ι B.w (B.y i) (b i) hw hz (hy i)
  rw [h0,hm,ho _ hn] at hd
  simp only [ENat.toNat_zero,Nat.cast_zero] at hd
  omega

/-- Every nonzero boundary value ensures the corresponding function
has the full common pole order at that place. -/
theorem BranchList.branch_divisor_eq (h : BranchList b T P) (i : Fin 5)
    (hi : ∀ j : BoundaryIndex P, boundaryRows P j i ≠ 0) :
    branchDivisor b = (natDegreeBound AA (b i))⁻ := by
  ext p
  change branchDivisor b p = max (-(natDegreeBound AA (b i) p)) 0
  rw [valuationIdentityIdentity_3]
  have hn := (branch_extremum b p).1
  by_cases hz : branchDivisor b p = 0
  · have hu := (branch_extremum b p).2.1 i
    omega
  let j : ↥T := ⟨p,h.poles (Finsupp.mem_support_iff.mpr hz)⟩
  have hj : mult P j ≠ 0 := by
    obtain ⟨_,_,_,hm,_⟩ := h.expansion j
    exact hm.trans_ne hz
  have hv : p.valuationIdentity (b i) = -(branchDivisor b p) :=
    (h.expansion j).pole_order i (hi ⟨j,hj⟩)
  omega

theorem BranchList.pole_rank (h : BranchList b T P) (i : Fin 5)
    (hi : ∀ j : BoundaryIndex P, boundaryRows P j i ≠ 0)
    (hd : 0 < (branchDivisor b).degree) :
    Transcendental AA (b i) ∧ (branchDivisor b).degree = (finrank AA⟮b i⟯ D : ℤ) := by
  have he := h.branch_divisor_eq i hi
  have ht : Transcendental AA (b i) := by
    apply transcendentalIffRange.mpr
    rintro ⟨c,hc⟩
    have hz : natDegreeBound AA (b i) = 0 := by
      ext p
      rw [valuationIdentityIdentity_3,← hc,p.algebraMapEqZero,Finsupp.zero_apply]
    rw [he,hz,negPart_zero,map_zero] at hd
    exact lt_irrefl _ hd
  exact ⟨ht,by rw [he,degreeEqFinrank ht]⟩

#print axioms BranchList.branch_divisor_eq
#print axioms BranchList.pole_rank
end Buchi.S2
