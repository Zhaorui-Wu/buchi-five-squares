import TriTop
import ContactEnergy
import ContactCharts
import JointSlots

open MvPolynomial WittVector Buchi.S10
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
namespace Buchi.S6
noncomputable section

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "R" => MvPolynomial XY k
local notation "V" => planeWitt k p 1
local notation "δ" => triScale k p

/-- Squaring has ordinary energy ≤ j p^j. Dropping the slots ≥ n first
    improves the quadratic weight to at most (n-1) j p^j. -/
theorem second_init_bound (n : ℕ) (j : Fin 22) :
    (δ (((init n V)^2).coeff j.val)).natDegree ≤ (n-1)*(j.val*p^j.val) := by
  let E := chartEval k p (init n V) 0
  let w : XY → ℕ := fun v => (n-1) * energy p v
  have he : E ((planeWitt k p 0 ^ 2).coeff j.val) = ((init n V)^2).coeff j.val := by
    have h : truncate 22 (WittVector.map E.toRingHom (planeWitt k p 0)) =
        truncate 22 (init n V) := chart_on_plane k p (init n V) 0 0
    have hs := congrArg (fun x => x^2) h
    rw [← map_pow,← map_pow,← map_pow] at hs
    exact wittVectorIffCoeff.mp hs _ j.isLt
  rw [← he]
  apply S9.slotScale_pure
  apply (global_mem_iff ..).mp
  refine weighted_subst w (triWeight p) E.toRingHom ?_ ?_ _ _ ?_
  · intro c
    change E (C c) ∈ _
    rw [← algebraMap_eq,AlgHom.commutes,algebraMap_eq]
    exact global_const _ _
  · rintro ⟨⟨b,l⟩,hl⟩
    change E (X _) ∈ _
    erw [chart_eval_X]
    fin_cases b
    · change (init n V).coeff l ∈ _
      by_cases h : l < n
      · simp only [init,select,coeff_mk,ite_eq_left h]
        erw [planeWitt,aevalIdentityIdentity (dep := depInProof 2 22) (l := 1) hl]
        rw [global_mem_iff]
        intro a ha
        rw [support_X,Finset.mem_singleton] at ha
        rw [ha,Finsupp.weight_single,one_smul]
        change l^2 * p^l ≤ (n-1)*(l*p^l)
        rw [pow_two,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      · simp [init,select,h]
    · change (0 : WittVector p R).coeff l ∈ _
      rw [WittVector.zero_coeff]
      exact Submodule.zero_mem _
  · intro a ha
    have hd := Nat.mul_le_mul_left (n-1)
      ((global_mem_iff ..).mp (square_slot_energy k p j.val j.isLt) a ha)
    simpa only [w,Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum,
      mul_left_comm (n-1)] using hd

theorem second_drop_bound (i : Fin 22) :
    S7.FlowDeg δ ((i.val-1)*i.val) (truncate 22 (init i.val (V^2))) := by
  intro j
  rw [coeff_truncate]
  by_cases h : j.val < i.val
  · have he : truncate i.val (init i.val V) = truncate i.val V := by
      apply wittVectorIffCoeff.mpr
      intro l hl
      simp [init,select,hl]
    have he' := congrArg (fun z => z^2) he
    rw [← map_pow,← map_pow] at he'
    simp only [init,select,coeff_mk,ite_eq_left h]
    rw [← wittVectorIffCoeff.mp he' j.val h]
    apply (second_init_bound k p i.val j).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.le)
  · simp [init,select,h]

#print axioms second_init_bound
#print axioms second_drop_bound
end
end Buchi.S6
