import InputValues
import RootWeight
import ExcludeHeight

open Buchi.S10 Buchi.S11 Buchi.S11.Source06
namespace Buchi.S5.Input

theorem exclude_ready {Y : Roots} {H : ℕ} (m : Witness Y (Real.log H))
    (d : Fin 10 → Fin 5 → ℕ) (hY : RootBounds Y H) :
    exclusion (values m d) x y t v root ≠ 0 ∧
    intLogHeight (exclusion (values m d) x y t v root) ≤
      primeK * (16*(M₁:ℝ)*Real.log H) := by
  have he : (Matrix.of (fun i j : Fin (degreeCap+1) => values m d (v (i.val+j.val)))) =
      Matrix.of (fun i j : Fin (degreeCap+1) => m.V (i.val+j.val)) := by
    ext i j
    exact val_v m d _ (by omega)
  rw [exclusion,he]
  constructor
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hY.T_pos.ne' hY.S_ne)
      m.positive.ne') m.det) (Finset.prod_ne_zero_iff.mpr ?_)
    intro i _
    exact Int.ofNat_ne_zero.mpr (hY.pos i).ne'
  · refine exclude_height _ hY.one_le_log (T Y) (S Y) (T Y - m.shift) m.V
      (fun i => (Y i : ℤ)) hY.T_height hY.S_height m.small ?_ ?_
    · intro j hj
      refine le_trans ?_ m.small
      apply (div_le_div_iff_of_pos_right hY.log_pos).mp
      exact (m.cost j hj).trans (sub_le_self _ (by positivity))
    · intro i
      rw [intLogHeight,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      apply Real.log_le_log (by positivity)
      exact max_le (by exact_mod_cast (show 1 ≤ H by have := hY.large; omega))
        (by exact_mod_cast hY.upper i)

#print axioms exclude_ready
end Buchi.S5.Input
