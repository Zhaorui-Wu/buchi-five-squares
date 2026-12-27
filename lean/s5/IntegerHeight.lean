import SignedWindow
import ShortPolynomial
open Buchi.S4.Window Buchi.S11.Source06
namespace Buchi.S5

/-- The actual short-relation proposition still required from §§2–4.
Only windows of large height are used, and the roots have been oriented. -/
def ShortExclusion : Prop :=
  ∀ {Y : Roots} {H : ℕ}, RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 → P.totalDegree ≤ 8*M →
      (∀ e, |(P.coeff e : ℝ)| ≤ Real.exp (dy 194 ^ 4 * (1+4*c*Real.log H))) →
      MvPolynomial.eval ![T Y,S Y] P ≠ 0

/-- §§5–11. Both external inputs are propositions, not new axioms. -/
theorem integer_height_of_short (hp : PrimeBudget) (hs : ShortExclusion)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 := by
  by_contra hbig
  obtain ⟨Y,H,hY,hn,hH⟩ := orient_big hz hne hbig
  have ha : Input.Short Y H ∨ T Y = 4 :=
    or_iff_not_imp_right.mpr (fun ht => Input.short_of_large hp hY ht hH)
  obtain ⟨P,hP,hd,hc,he⟩ := Input.polynomial_of_short ha hY.large
  exact hs hY hn hH P hP hd hc he

#print axioms integer_height_of_short
end Buchi.S5
