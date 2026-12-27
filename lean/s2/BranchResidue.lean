import BranchGeometryList

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial Buchi.S2.FourBranch Buchi.S3.Param Buchi.S5
namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D}

variable {T : Finset (valuationSubringInProof AA D)} {P : ↥T → FourBranch AA}

omit [submoduleInProof_4 AA D] in
theorem BranchList.constant (h : BranchList b T P) {i : Fin 5} {n : ℕ}
    (hi : b i = (n : D)) (q : BoundaryIndex P) :
    boundaryRows P q i = 0 := by
  obtain ⟨ι,_,_,_,hy⟩ := h.expansion q.val
  have hw : (P q.val).w.constantCoeff = 0 := by
    apply PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp
    intro he
    apply q.property
    simp [mult,he]
  have hx : (P q.val).y i = (P q.val).w * n := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hy,hi,map_natCast,map_mul,map_natCast]
  change ((P q.val).y i).constantCoeff = 0
  rw [hx,map_mul,hw,zero_mul]

omit [submoduleInProof_4 AA D] in
theorem BranchList.specialized [CharZero D] (h : BranchList b T P)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0)
    (i : Fin 5) (hi : a i = (Y i:E)) (q : BoundaryIndex P) : boundaryRows P q i = 0 := by
  apply h.constant (n := Y i) _ q
  have hg := (he (X i - (Y i : MvPolynomial (Fin 5) ℚ))).mp (by simp [hi])
  simpa [sub_eq_zero] using hg

theorem BranchList.chart (h : BranchList b T P) (hg : 0 < (branchDivisor b).degree)
    {y : Fin 5 → AA} (ho : GaloisRows P y) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ ∀ j : BoundaryIndex P, boundaryRows P j i ≠ 0 := by
  obtain ⟨hn,hy⟩ := ho.boundary (by rw [h.totals.1]; exact hg)
  obtain ⟨i,hi,hnz⟩ := project_chart hn hy
  refine ⟨i,hi,fun j => ?_⟩
  obtain ⟨σ,hσ⟩ := ho j.val j.property
  exact hσ.denom (hnz σ)

#print axioms BranchList.specialized
#print axioms BranchList.chart
end
end Buchi.S2
