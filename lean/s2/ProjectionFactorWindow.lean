import ProjectionFactorBudget
import MordellReturnWindow
open Real
noncomputable section
namespace Buchi.S2.ProjectionFactor
open Buchi.S4 Buchi.S4.Window
local notation "P" => MvPolynomial (Fin 2) ℤ
variable {m : ℕ} {F J : P} {β : ℝ}

/-- Bound the log-sup with a coordinate 1 adjoined. No positivity
condition on β is needed; nonvanishing of J forces a coefficient of
its factor F of absolute value at least one. -/
theorem coeffLogSup_P (hm : 2^21 ≤ m) (hdiv : F ∣ J) (hne : J ≠ 0)
    (hd : J.totalDegree ≤ 16*m)
    (hW : ∑ e ∈ J.support, |(J.coeff e:ℝ)| ≤ W m β) :
    1 + coeffLogSup F ≤ (m:ℝ)^3 + 8*β := by
  obtain ⟨G,hJ⟩ := hdiv
  have hF : F ≠ 0 := left_ne_zero_of_mul (hJ ▸ hne : F*G ≠ 0)
  obtain ⟨e,he,hs⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF)
    (fun e => (F.coeff e).natAbs)
  have hpos : 0 < (F.coeff e).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp he)
  rw [coeffLogSup,hs,max_eq_left hpos,add_comm]
  apply le_trans _ (budget_P hm β)
  apply add_le_add _ le_rfl
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mpr
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact factor_bound hJ hne hd hW e

/-- The precise coefficient parameter of §4.1 from the eliminant data (P). -/
theorem coeffLogSup_L (h : ℝ) (hdiv : F ∣ J) (hne : J ≠ 0)
    (hd : J.totalDegree ≤ B)
    (hW : ∑ e ∈ J.support, |(J.coeff e:ℝ)| ≤
      W (16*M) (dy 194 ^ 4 * (1 + 4*c*h))) :
    1 + coeffLogSup F ≤ L h := by
  have hd' : J.totalDegree ≤ 16*(16*M) := hd.trans (by decide +kernel : B ≤ 16*(16*M))
  have hp := coeffLogSup_P (by decide +kernel : 2^21 ≤ 16*M) hdiv hne hd' hW
  rw [Nat.cast_mul,Nat.cast_ofNat] at hp
  unfold L
  exact hp.trans_eq (by ring)

#print axioms coeffLogSup_L
end Buchi.S2.ProjectionFactor
