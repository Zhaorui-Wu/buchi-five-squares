import ProjectFront
import SingularRoot
open Buchi.S4.Window
namespace Buchi.S2

theorem singular_absorb {H : ℕ} (hh : tower 216 ≤ H) :
    (B:ℝ)^10 * (L (Real.log H)+1) < Real.log H := by
  have h := log_window hh
  have h1 := lambda_one ((dy_pos _).le.trans h)
  have h0 := le_trans zero_le_one h1
  have ht := Real.log_nonneg (Nat.one_le_cast.mpr (tower_pos 210) : (1:ℝ) ≤ tower 210)
  have hb : (B:ℝ)^10 + (B:ℝ)^10 ≤ dy K := by
    apply (add_le_add (pow_le_pow_left₀ (by positivity) B_bound 10)
      (pow_le_pow_left₀ (by positivity) B_bound 10)).trans
    rw [dy_pow,dy_add]
    exact dy_mono (by decide +kernel)
  apply lt_of_le_of_lt _ (absorb h)
  unfold majorant
  iterate 3 apply le_add_of_le_of_nonneg _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity : 0 ≤ (B:ℝ)^10)).trans ?_
  rw [mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_right hb h0

theorem singular_no_root {H : ℕ} (hh : tower 216 ≤ H)
    {z : ℤ} (hz : (H:ℤ) ≤ z) {p : Polynomial ℤ} (hp : p ≠ 0)
    (hc : ∀ k, |(p.coeff k:ℝ)| ≤ Real.exp ((B:ℝ)^9 * (L (Real.log H)+1))) :
    p.eval z ≠ 0 := by
  intro he
  exact (singular_absorb hh).not_ge (singular_root hp he hz ((tower_pos 216).trans_le hh)
    (by decide +kernel : 2 ≤ B) (lambda_one ((dy_pos _).le.trans (log_window hh))) hc)

#print axioms singular_no_root
end Buchi.S2
