import Mathlib

open Polynomial
namespace Buchi.S2

/-- A nonzero integral root divides the lowest nonzero coefficient, even
when the constant term of the original polynomial is zero. -/
theorem root_trailing_bound {p : Polynomial ℤ} {z : ℤ}
    (hp : p ≠ 0) (he : p.eval z = 0) (hz : 0 < z) :
    z ≤ |p.trailingCoeff| := by
  have hd : X - C z ∣ p := dvd_iff_isRoot.mpr he
  have ht : (X - C z).trailingCoeff = -z := by
    rw [trailingCoeff_eq_coeff_zero (by simp [hz.ne'])]
    simp
  apply Int.le_of_dvd (abs_pos.mpr (trailingCoeff_nonzero_iff_nonzero.mpr hp))
  obtain ⟨q,hq⟩ := hd
  rw [hq, trailingCoeff_mul, ht, abs_mul, abs_neg, abs_of_pos hz]
  exact dvd_mul_right _ _

theorem singular_root {p : Polynomial ℤ} {H B : ℕ} {L : ℝ} {z : ℤ}
    (hp : p ≠ 0) (he : p.eval z = 0) (hz : (H:ℤ) ≤ z)
    (hH : 0 < H) (hb : 2 ≤ B) (hl : 1 ≤ L)
    (hc : ∀ k, |(p.coeff k : ℝ)| ≤ Real.exp ((B:ℝ)^9*(L+1))) :
    Real.log (H:ℝ) ≤ (B:ℝ)^10*(L+1) := by
  have h := hz.trans (root_trailing_bound hp he (by omega))
  have hh : (H:ℝ) ≤ |(p.coeff p.natTrailingDegree : ℝ)| := by
    unfold trailingCoeff at h
    exact_mod_cast h
  have hB : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  refine ((Real.log_le_iff_le_exp (by positivity : 0 < (H:ℝ))).mpr
    (hh.trans (hc _))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by decide : 9 ≤ 10)) (by linarith)

#print axioms singular_root
end Buchi.S2
