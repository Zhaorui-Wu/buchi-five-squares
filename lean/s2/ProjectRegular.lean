import SingularAbsorb
import SingularBudget
import SingularVertical
open Buchi.S4.Window MvPolynomial
namespace Buchi.S2
open ProjectChoice

/-- The projected integral point is unramified over Z. Both the vertical
and singular cases contradict the same explicit height inequality. -/
theorem Projected.regular {R : Type} [CommRing R] {a : Fin 5 → R} {Y : S5.Roots}
    {H t : ℕ} {i : Fin 5} {F : MvPolynomial (Fin 2) ℤ}
    (p : Projected a Y H i t F) (hh : tower 216 ≤ H) :
    0 < F.degreeOf 0 ∧
    eval ![(Y i:ℤ),Z t (fun j => (Y j:ℤ))] (pderiv 0 F) ≠ 0 := by
  have hb : 0 < B := by decide +kernel
  have h1 : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hb
  have hl := lambda_one ((dy_pos _).le.trans (log_window hh))
  have hl' := add_nonneg (zero_le_one.trans hl) zero_le_one
  have hd : 0 < F.degreeOf 0 := by
    by_contra! he
    obtain ⟨q,hq,heq,hc⟩ := vertical_poly p.irr.ne_zero
      (Nat.eq_zero_of_le_zero he) p.actual p.height
    apply singular_no_root hh p.dominates hq _ heq
    exact fun k => (hc k).trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left hl' (one_le_pow₀ h1))))
  refine ⟨hd,fun hx => ?_⟩
  have hc := (singular_budget F B _ hb p.degree p.height).2
  apply singular_no_root hh p.dominates (singularRes_ne_zero p.irr hd) _ (singularRes_zero hd p.actual hx)
  exact fun k => (hc k).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (by decide : 8 ≤ 9)) hl'))

#print axioms Projected.regular
end Buchi.S2
