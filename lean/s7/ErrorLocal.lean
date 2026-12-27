import ErrorSupport
import ErrorQuadratic

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial WittVector
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}
    (ρ : κ → MvPolynomial ι ℤ) (r : Fin 5 → ι) (d e : MarkData ι κ)
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B
def quadSet : Set E := {v | (ρ v.1.1).totalDegree ≤ 2}
local notation "Q" => (quadSet ρ)
local notation "ψ" => (keepErrors A Q)
local notation "ω" => (flowMap p ψ)

theorem kept_label (z : ι) : ω (rawLabel p K κ z) = rawLabel p K κ z := by
  apply TruncatedWittVector.ext
  intro j
  simp only [rawLabel,flowMap_coeff,keepErrors_C]

theorem kept_error (a : κ) (ha : (ρ a).totalDegree ≤ 2) :
    ω (rawError p K ι a) = rawError p K ι a := by
  apply TruncatedWittVector.ext
  intro j
  rw [flowMap_coeff,rawError,coeff_truncate,aevalIdentity,WittVector.coeff_mk,
    dite_eq_left j.isLt]
  exact keepErrors_X A Q _ ha

variable {x y : ι}
theorem kept_root (hd : d.Valid ρ x y r) : ω (solvedRoot p K d) = solvedRoot p K d := by
  rw [solvedRoot,map_add,map_mul,kept_label,kept_label,kept_error p K ρ _ (d.quadratic hd).1]

theorem kept_solution [CharP K p] (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.Valid ρ x y r) (he : e.Valid ρ x y r) :
    ω (solvedT p K r d e) = solvedT p K r d e ∧
    ω (solvedS p K r d e) = solvedS p K r d e ∧
    ∀ j, ω (solvedY p K r d e j) = solvedY p K r d e j := by
  have hy (j) : ω (solvedY p K r d e j) = solvedY p K r d e j := by
    unfold solvedY
    split
    · exact kept_root p K ρ r d hd
    split
    · exact kept_root p K ρ r e he
    · exact kept_label p K ρ _
  have hv (m : MarkData ι κ) (hm : m.Valid ρ x y r) :
      ω (solvedValue p K r d e m) = solvedValue p K r d e m := by
    rw [solvedValue,map_add,map_pow,hy,kept_error p K ρ _ (m.quadratic hm).2]
  have hs : ω (solvedS p K r d e) = solvedS p K r d e := by
    rw [solvedS,slope,map_mul,(mark_difference_unit p B hp d.i e.i hij).map_ringInverse,
      map_sub,map_sub,map_sub,map_sub,map_pow,map_pow,hv d hd,hv e he]
    simp only [map_natCast]
  refine ⟨?_,hs,hy⟩
  unfold solvedT intercept
  rw [map_sub,map_sub,hv d hd,map_pow,map_natCast,map_mul,map_natCast]
  change _ - _ - _ * ω (solvedS p K r d e) = _
  rw [hs]
  rfl

#print axioms kept_solution
end
end Buchi.S7
