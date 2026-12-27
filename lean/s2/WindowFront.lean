import IntegerHeight
import WindowMass
open MvPolynomial Buchi.S4.Window Buchi.S11.Source06 Buchi.S5
namespace Buchi.S2
noncomputable section

def betaH (H : ℕ) := dy 194 ^ 4 * (1+4*c*Real.log H)

theorem betaH_nonneg {H : ℕ} (h : 1 ≤ H) : 0 ≤ betaH H := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr h : (1:ℝ) ≤ H)
  have hc : 0 < c := inv_pos.mpr (dy_pos _)
  unfold betaH
  positivity

/-- An oversized nontrivial integral quintuple produces an actual plane
equation on the *roots* (rather than on the square and its slope). -/
theorem large_window_curve (hp : PrimeBudget) {Y : Roots} {H : ℕ}
    (hY : RootBounds Y H) (hH : tower 216 ≤ H) :
    ∃ A : MvPolynomial (Fin 2) ℤ, A ≠ 0 ∧ A.totalDegree ≤ 16*M ∧
      coeffMass A ≤ Real.exp (betaH H + 3 * ((16*M:ℕ):ℝ)) ∧
      eval ![(Y 0:ℤ),(Y 1:ℤ)] A = 0 := by
  have ha : Input.Short Y H ∨ T Y = 4 :=
    or_iff_not_imp_right.mpr (fun ht => Input.short_of_large hp hY ht hH)
  obtain ⟨P,hP,hd,hc,he⟩ := Input.polynomial_of_short ha hY.large
  refine ⟨windowSubst P,windowSubst_ne_zero hP,?_,?_,?_⟩
  · exact (windowSubst_degree P).trans ((Nat.mul_le_mul_left 2 hd).trans
      (by decide +kernel : 2 * (8*M) ≤ 16*M))
  · rw [show ((16*M:ℕ):ℝ) = 2*((8*M:ℕ):ℝ) by push_cast; ring]
    exact windowMass P (8*M) (betaH H) (by decide +kernel) hd hc
  · rw [eval_windowSubst]
    exact he

#print axioms large_window_curve
end
end Buchi.S2
