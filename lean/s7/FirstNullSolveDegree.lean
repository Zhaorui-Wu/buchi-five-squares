import FirstNullSolve
import FlowRees

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Polynomial WittVector Buchi.S9 Buchi.S11
open scoped Ring
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B
local notation "σ" => slotScale (actualScale K ι p 21) (fun v : E => p ^ Prod.snd (Subtype.val v))

theorem rawLabel_degree (x : ι) : FlowDeg σ 1 (rawLabel p K κ x) := by
  intro j
  rw [rawLabel,flowMap_coeff,slotScale,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
    coe_mapRingHom,one_mul,originalWitt,coeff_truncate,aevalIdentity,WittVector.coeff_mk,
    dite_eq_left j.isLt]
  refine natDegree_map_le.trans ?_
  erw [actualScale_X]
  exact natDegree_mul_le.trans (by simp)

theorem rawError_degree (a : κ) : FlowDeg σ 1 (rawError p K ι a) := by
  intro j
  rw [rawError,coeff_truncate,aevalIdentity,WittVector.coeff_mk,dite_eq_left j.isLt,
    slotScale,one_mul]
  erw [MvPolynomial.eval₂Hom_X']
  exact natDegree_mul_le.trans (by simp)

theorem solvedRoot_degree (d : MarkData ι κ) : FlowDeg σ 2 (solvedRoot p K d) := by
  exact ((rawLabel_degree p K d.g).mul (rawLabel_degree p K d.h)).add
    ((rawError_degree p K d.lam).mono (by decide))

variable (r : Fin 5 → ι) (d e : MarkData ι κ)

theorem solvedY_degree (i : Fin 5) : FlowDeg σ 2 (solvedY p K r d e i) := by
  unfold solvedY
  split
  · exact solvedRoot_degree p K d
  split
  · exact solvedRoot_degree p K e
  · exact (rawLabel_degree p K _).mono (by decide)

theorem solvedValue_degree (m : MarkData ι κ) :
    FlowDeg σ 4 (solvedValue p K r d e m) := by
  have hy := solvedY_degree p K r d e m.i
  rw [solvedValue,pow_two]
  exact (hy.mul hy).add ((rawError_degree p K _).mono (by decide))

variable [CharP K p]

/-- Solving two marks increases the root budget from one to two,
and the budgets of T and S to four. Division by j-i costs no degree. -/
theorem solved_degree (hp : 21 < p) (hij : d.i ≠ e.i) :
    FlowDeg σ 4 (solvedT p K r d e) ∧ FlowDeg σ 4 (solvedS p K r d e) ∧
      ∀ i, FlowDeg σ 2 (solvedY p K r d e i) := by
  have hv (m : MarkData ι κ) :
      FlowDeg σ 4 (solvedValue p K r d e m - (m.i.val : W)^2) :=
    (solvedValue_degree p K r d e m).sub
      (((FlowDeg.nat σ m.i.val).pow_const 2).mono (by decide))
  have hu := mark_difference_unit p B hp d.i e.i hij
  have hi : FlowDeg σ 0 (((e.i.val : W) - (d.i.val : W))⁻¹ʳ) := by
    apply FlowDeg.constant
    rw [hu.map_ringInverse,hu.map_ringInverse,map_sub,map_sub,map_natCast,
      map_natCast,map_natCast,map_natCast]
  have hs : FlowDeg σ 4 (solvedS p K r d e) := hi.mul ((hv e).sub (hv d))
  exact ⟨(hv d).sub ((FlowDeg.nat σ d.i.val).mul hs), hs, solvedY_degree p K r d e⟩

#print axioms solved_degree
end
end Buchi.S7
