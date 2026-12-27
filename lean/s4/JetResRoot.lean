import JetResHeight
import TraceFromRRRoot

open Polynomial NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD
variable {K : Type} [Field K] [NumberField K]

/-- Even when the raw specialization of the eliminant is zero, its first
nonzero slice has the very same joint adelic bound. -/
theorem jetRes_root {R : K[X][X]} {q : K[X]} {j : ℕ} {z : K} {l : ℝ}
    (hl : 1 ≤ l) (h : BiBound R ((B:ℝ)^13*l)) (hq : q ≠ 0) (hz : q.eval z = 0)
    (hd : q.natDegree ≤ B) (hc : ∀ i, q.coeff i = (R.coeff i).coeff j) :
    absoluteLogHeight z ≤ (B:ℝ)^14*l := by
  obtain ⟨u,hu,h⟩ := h
  have hz' : Polynomial.aeval z q = 0 := by simpa using hz
  apply (rootHeight hu hq hz' (fun p i => by simpa [hc] using h p i j)).trans
  have h₁ : (B:ℝ)^13 + (B+1) ≤ (B:ℝ)^14 :=
    by exact_mod_cast (by decide +kernel : B^13 + (B+1) ≤ B^14)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hl))
  rw [add_mul]
  exact add_le_add le_rfl ((add_le_add (Nat.cast_le.mpr hd) le_rfl).trans
    (le_mul_of_one_le_right (by positivity) hl))

#print axioms jetRes_root
end Buchi.S4.Window.NF.RR.JD
