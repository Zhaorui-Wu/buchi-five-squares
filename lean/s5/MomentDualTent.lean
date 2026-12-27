import MomentDualParseval

open Finset ZMod
namespace Buchi.S5.Dual
noncomputable section

def tent (s j : ℕ) : ℝ := (min j (2*s+1-j) : ℕ)
def win (s : ℕ) (j : Fin (2*s+1)) := tent s (j.val+1)
def diff (s : ℕ) (j : Fin (2*s+1)) := win s j - tent s j.val

def power {s : ℕ} (w : Fin (2*s+1) → ℝ) : ℝ := ∑ j, (w j)^2

theorem win_lower (s : ℕ) : (s:ℝ)^3 ≤ 8 * power (win s) := by
  have ht : (s : ℝ) / 2 ≤ ↑(s - s/2) := by
    have h : (s:ℝ) ≤ 2 * ↑(s - s/2) := by exact_mod_cast (show s ≤ 2*(s-s/2) by omega)
    linarith
  have e : power (win s) = ∑ j ∈ range (2*s+1), tent s (j+1)^2 := by
    unfold power win
    exact Fin.sum_univ_eq_sum_range (fun j => tent s (j+1)^2) _
  rw [e]
  have step : (s:ℝ)/2 * ((s:ℝ)/2)^2 ≤ ∑ j ∈ range (2*s+1), tent s (j+1)^2 := by
    calc
      _ ≤ ↑(s - s/2) * ((s:ℝ)/2)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      _ = ∑ _j ∈ Ico (s/2) s, ((s:ℝ)/2)^2 := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (s/2) s, tent s (j+1)^2 := by
        apply sum_le_sum
        intro j hj
        obtain ⟨lo,hi⟩ := mem_Ico.mp hj
        have h : (s:ℝ) ≤ 2 * tent s (j+1) := by
          unfold tent
          exact_mod_cast (show s ≤ 2 * min (j+1) (2*s+1-(j+1)) by omega)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_range.mpr (by have := (mem_Ico.mp hj).2; omega))
        (fun _ _ _ => sq_nonneg _)
  linarith

theorem win_pos {s : ℕ} (hs : 0 < s) : 0 < power (win s) := by
  linarith only [win_lower s, show (0:ℝ) < (s:ℝ)^3 by positivity]

theorem diff_upper {s : ℕ} (hs : 0 < s) :
    (s:ℝ)^2 * power (diff s) ≤ 24 * power (win s) := by
  have h : power (diff s) ≤ 3 * (s:ℝ) := by
    refine (Finset.sum_le_sum (s := univ) (g := fun _ => (1:ℝ)) ?_).trans ?_
    · intro j _
      let m := min j.val (2*s+1-j.val)
      let n := min (j.val+1) (2*s+1-(j.val+1))
      have h1 : (m : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show m ≤ n+1 by unfold m n; omega)
      have h2 : (n : ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show n ≤ m+1 by unfold m n; omega)
      change ((n:ℝ)-m)^2 ≤ 1
      nlinarith
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast (show 2*s+1 ≤ 3*s by omega)
  linarith only [win_lower s, mul_le_mul_of_nonneg_left h (sq_nonneg (s:ℝ))]

theorem pulse_diff {t : ℕ} [NeZero t] (s : ℕ) (v : ZMod t) :
    pulse (diff s) v = (1-stdAddChar v) * pulse (win s) v := by
  let f (j : ℕ) := (tent s j : ℂ) * stdAddChar ((j:ZMod t)*v)
  have e : stdAddChar v * pulse (win s) v = ∑ j : Fin (2*s+1), f j.val := by
    unfold pulse
    rw [mul_sum]
    have e1 : stdAddChar v * (∑ j : Fin (2*s+1),
        (win s j : ℂ)*stdAddChar ((j.val:ZMod t)*v)) =
        ∑ j : Fin (2*s+1), f (j.val+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [f, win, Nat.cast_add, Nat.cast_one, add_mul, one_mul, AddChar.map_add_eq_mul]
      ring
    rw [← mul_sum, e1, Fin.sum_univ_eq_sum_range (fun i => f (i+1)), Fin.sum_univ_eq_sum_range f]
    have zero : f 0 = 0 := by simp [f, show tent s 0 = 0 by unfold tent; rw [min_eq_left (Nat.zero_le _), Nat.cast_zero]]
    have last : f (2*s+1) = 0 := by
      have he : tent s (2*s+1) = 0 := by
        unfold tent
        rw [Nat.sub_self, min_eq_right (Nat.zero_le _), Nat.cast_zero]
      simp only [f, he, Complex.ofReal_zero, zero_mul]
    have eh := sum_range_succ' f (2*s+1)
    rw [sum_range_succ, last, zero, add_zero, add_zero] at eh
    exact eh.symm
  rw [sub_mul, one_mul, e]
  simp only [pulse, diff, f, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

#print axioms pulse_diff
#print axioms diff_upper
end
end Buchi.S5.Dual
