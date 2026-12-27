import BranchRoot
import PrimitivePoles

/-! If no branch has a given slope, the sheared function has exactly
the full pole divisor. This works with arbitrary multiple branches. -/
open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S4 Module
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
    {P : ↥T → FourBranch AA} {i : Fin 5} {t : ℕ}

theorem BranchList.z_mem (h : BranchList b T P)
    (hw : ∀ p, boundaryRows P p i ≠ 0) (t : ℕ) :
    Z t b ∈ pImpl (natDegreeBound AA (b i))⁻ := by
  apply Submodule.sum_mem
  intro j _
  have hb : b j ∈ pImpl (natDegreeBound AA (b i))⁻ := by
    apply poleOrderIff.mpr
    intro p
    have hl := (branch_extremum b p).2.1 j
    rw [h.branch_divisor_eq i hw,negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,
      Finsupp.zero_apply,valuationIdentityIdentity_3] at hl
    omega
  simpa only [Algebra.smul_def,map_pow,map_natCast] using
    Submodule.smul_mem _ ((t:AA)^j.val) hb

omit [submoduleInProof_4 AA D] in
theorem BranchList.shear_order (h : BranchList b T P) (c : AA)
    (p : BoundaryIndex P) (hmiss : Z t (boundaryRows P p) ≠ c * boundaryRows P p i) :
    p.val.val.valuationIdentity (Z t b - algebraMap AA D c * b i) =
      -(branchDivisor b p.val.val) := by
  obtain ⟨ι,ho,hw,hm,hy⟩ := h.expansion p.val
  let w := (P p.val).w
  let y := (P p.val).y
  let f := Z t y - PowerSeries.C c * y i
  have h0 : f.constantCoeff ≠ 0 := by
    simp only [f,Z,map_sub,map_sum,map_mul,map_pow,map_natCast,PowerSeries.constantCoeff_C]
    exact sub_ne_zero.mpr hmiss
  have hz : f ≠ 0 := fun e => h0 (by rw [e,map_zero])
  have hZ : emb (Z t y) = emb w * ι (Z t b) := by
    unfold Z
    rw [map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [y,w,map_mul,map_pow,map_natCast,hy]
    ring
  have he : emb f = emb w * ι (Z t b - algebraMap AA D c * b i) := by
    rw [show f = Z t y - PowerSeries.C c * y i from rfl,
      map_sub,hZ,map_mul, HahnSeries.ofPowerSeries_C,hy i,
      map_sub,map_mul,ι.commutes,LaurentSeries.algebraMap_apply]
    unfold w
    ring
  obtain ⟨hd,hn⟩ := branch_distance ι w f _ hw hz he
  have hf : f.order = 0 := not_not.mp (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not.mpr h0)
  rw [hf,hm,ho _ hn] at hd
  simp only [ENat.toNat_zero,Nat.cast_zero] at hd
  omega

theorem BranchList.shear_rank (h : BranchList b T P)
    (hw : ∀ p, boundaryRows P p i ≠ 0) (ht : Transcendental AA (b i))
    (c : AA) (hmiss : ∀ p, Z t (boundaryRows P p) ≠ c * boundaryRows P p i) :
    let z := Z t b - algebraMap AA D c * b i
    Transcendental AA z ∧ finrank AA⟮z⟯ D = finrank AA⟮b i⟯ D := by
  let z := Z t b - algebraMap AA D c * b i
  have hz : z ∈ pImpl (natDegreeBound AA (b i))⁻ := by
    have hm : b i ∈ pImpl (natDegreeBound AA (b i))⁻ :=
      poleOrderIff.mpr (fun _ => min_le_left _ _)
    unfold z
    rw [← Algebra.smul_def]
    exact Submodule.sub_mem _ (h.z_mem hw t) (Submodule.smul_mem _ c hm)
  have he : (natDegreeBound AA z)⁻ = (natDegreeBound AA (b i))⁻ := by
    ext p
    simp only [negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,
      valuationIdentityIdentity_3]
    have hb : branchDivisor b p = max (-p.valuationIdentity (b i)) 0 := by
      rw [h.branch_divisor_eq i hw,negPart_def,Finsupp.sup_apply,Finsupp.neg_apply,
        Finsupp.zero_apply,valuationIdentityIdentity_3]
    by_cases h0 : branchDivisor b p = 0
    · have hl := poleOrderIff.mp hz p
      omega
    let j : ↥T := ⟨p,h.poles (Finsupp.mem_support_iff.mpr h0)⟩
    have hj : FourBranch.mult P j ≠ 0 := by
      obtain ⟨_,_,_,hm,_⟩ := h.expansion j
      exact hm.trans_ne h0
    have hp : p.valuationIdentity z = -(branchDivisor b p) :=
      h.shear_order c ⟨j,hj⟩ (hmiss _)
    omega
  have ht' : Transcendental AA z := by
    apply transcendentalIffRange.mpr
    rintro ⟨a,ha⟩
    have hd := branch_positive b ⟨i,ht⟩
    have hz' : natDegreeBound AA z = 0 := by
      ext p
      rw [valuationIdentityIdentity_3,← ha,p.algebraMapEqZero,Finsupp.zero_apply]
    rw [h.branch_divisor_eq i hw,← he,hz',negPart_zero,map_zero] at hd
    exact lt_irrefl _ hd
  refine ⟨ht',?_⟩
  have hf := congrArg Finsupp.degree he
  rw [degreeEqFinrank ht',degreeEqFinrank ht] at hf
  exact_mod_cast hf

#print axioms BranchList.shear_rank
end
end Buchi.S2
