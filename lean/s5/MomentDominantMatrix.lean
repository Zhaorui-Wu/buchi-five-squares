import Mathlib

open Finset
namespace Buchi.S5
noncomputable section

/-- Target each row at the next integer past (l+1) times the
    approximation error. This guarantees strict row dominance. -/
def momentTarget {l : ℕ} (R : ℝ) (r j : Fin l) : ℤ :=
  if j = r then ⌊((l : ℝ)+1)*R⌋₊ + (1 : ℤ) else 0

theorem moment_matrix {l : ℕ} {R : ℝ} (hR : 0 ≤ R) (W : Fin l → Fin l → ℤ)
    (hW : ∀ r j, |(W r j : ℝ) - (momentTarget R r j : ℝ)| ≤ R) :
    (Matrix.of W).det ≠ 0 ∧ ∀ r j, |(W r j : ℝ)| ≤ ((l : ℝ)+2)*R + 1 := by
  let m := ⌊((l : ℝ)+1)*R⌋₊
  have hlt : ((l : ℝ)+1)*R < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ ((l : ℝ)+1)*R := Nat.floor_le (by positivity)
  have hdiag (r : Fin l) : |(W r r : ℝ) - ((m : ℝ)+1)| ≤ R := by
    simpa [momentTarget, m] using hW r r
  have hoff (r j : Fin l) (h : j ≠ r) : |(W r j : ℝ)| ≤ R := by
    simpa [momentTarget, h] using hW r j
  constructor
  · let A := (Matrix.of W).map (Int.castRingHom ℝ)
    have hA : A.det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro r
      change ∑ j ∈ univ.erase r, ‖(W r j : ℝ)‖ < ‖(W r r : ℝ)‖
      simp only [Real.norm_eq_abs]
      calc
        _ ≤ ∑ _j ∈ univ.erase r, R :=
          sum_le_sum fun j hj => hoff r j (mem_erase.mp hj).1
        _ ≤ ∑ _j : Fin l, R :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hR)
        _ = l*R := by simp
        _ < (W r r : ℝ) := by linarith only [hlt, (abs_le.mp (hdiag r)).1]
        _ ≤ _ := le_abs_self _
    intro hz
    apply hA
    rw [show A = (Int.castRingHom ℝ).mapMatrix (Matrix.of W) from rfl,
      ← RingHom.map_det, hz, map_zero]
  · intro r j
    by_cases h : j = r
    · subst j
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith only [hm, hle, hR, (abs_le.mp (hdiag r)).1,
        (abs_le.mp (hdiag r)).2]
    · have hpos : 0 ≤ (l : ℝ) * R := by positivity
      linarith only [hpos, hoff r j h, hR]

#print axioms moment_matrix
end
end Buchi.S5
