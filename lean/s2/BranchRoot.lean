import BranchFunction
import BranchTop
import BranchTransferPlane

open AlgebraicFunctionFields.V MordellPlaneCurves.Arithmetic.PlaneModel
open MvPolynomial IntermediateField Buchi.S3.Param Buchi.S5
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [CharZero D] [Algebra AA D]
    {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
    {b : Fin 5 → D} {T : Finset (valuationSubringInProof AA D)}
    {P : ↥T → FourBranch AA}

theorem BranchList.root (h : BranchList b T P) (q : BoundaryIndex P)
    (he : ∀ F : MvPolynomial (Fin 5) ℚ, aeval a F = 0 ↔ aeval b F = 0)
    {i : Fin 5} {t : ℕ} {F : Binary} (hf : Projected a Y H i t F) :
    aeval ![boundaryRows P q i,Z t (boundaryRows P q)] (BoundaryFactors.top F) = 0 := by
  obtain ⟨ι,_,hw,_,hy⟩ := h.expansion q.val
  let w := (P q.val).w
  let y := (P q.val).y
  have hw0 : w.constantCoeff = 0 := by
    apply PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp
    intro hz
    apply q.property
    simp [FourBranch.mult,show (P q.val).w.order = 0 from hz]
  have hZ : emb (Z t y) = emb w * ι (Z t b) := by
    unfold Z
    rw [map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [y,w,map_mul,map_pow,map_natCast,hy]
    ring
  have hf' := projected_generic he hf.generic
  have hι : aeval ![ι (b i),ι (Z t b)] F = 0 := by
    let σ : D →ₐ[ℤ] LaurentSeries AA :=
      { ι.toRingHom with
        commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim
          (ι.toRingHom.comp (algebraMap ℤ D)) (algebraMap ℤ (LaurentSeries AA))) r }
    have hh := comp_aeval_apply ![b i,Z t b] σ F
    rw [hf',map_zero,show (fun j => σ (![b i,Z t b] j)) =
      ![ι (b i),ι (Z t b)] by funext j; fin_cases j <;> rfl] at hh
    exact hh.symm
  have hz : (Z t y).constantCoeff = Z t (boundaryRows P q) := by
    simp only [Z,map_sum,map_mul,map_pow,map_natCast]
    rfl
  have H := branch_top w (y i) (Z t y) hw hw0 _ _ (hy i) hZ F hι
  rw [hz] at H
  exact H

#print axioms BranchList.root
end
end Buchi.S2
