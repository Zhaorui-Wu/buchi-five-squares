import Constants
import Mathlib

namespace Buchi.S10

def bWt (p : ℕ) (i : Fin 22) : ℕ := (1 + 30 * i.val) * p ^ i.val
def cWt (p : ℕ) (i : Fin 22) : ℕ := if i.val = 0 then 3 else p ^ i.val

theorem b_pos (p : ℕ) (hp : 0 < p) (i : Fin 22) : 0 < bWt p i :=
  Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) (Nat.pow_pos hp)

theorem c_pos (p : ℕ) (hp : 0 < p) (i : Fin 22) : 0 < cWt p i := by
  unfold cWt
  split
  · exact Nat.succ_pos _
  · exact Nat.pow_pos hp

theorem contact_slope (p : ℕ) (i : Fin 22) :
    (s * p^21) * bWt p i ≤ (d * p^21) * cWt p i := by
  have hi : i.val ≤ 21 := Nat.le_of_lt_succ i.isLt
  have hs : (1 + 30 * i.val) * s ≤ d :=
    (Nat.mul_le_mul_right s (Nat.add_le_add_left (Nat.mul_le_mul_left 30 hi) 1)).trans
      check.2.2.2.1
  have hc : p ^ i.val ≤ cWt p i := by
    unfold cWt
    split
    · next h => rw [h, pow_zero]; decide
    · exact le_rfl
  calc
    _ = ((1 + 30 * i.val) * s) * (p^21 * p^i.val) := by unfold bWt; ac_rfl
    _ ≤ d * (p^21 * p^i.val) := Nat.mul_le_mul_right _ hs
    _ = (d * p^21) * p^i.val := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hc

private theorem prod_weights (n : ℕ) :
    ∏ i : Fin (n + 1), (1 + 30 * i.val) = weights n := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, weights, Nat.mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private theorem prod_c (p : ℕ) :
    ∏ i, cWt p i = 3 * ∏ i : Fin 22, p ^ i.val := by
  have he (i : Fin 22) : cWt p i = (if i = 0 then 3 else 1) * p ^ i.val := by
    by_cases h : i = 0
    · simp [cWt, h]
    · simp [cWt, h, show i.val ≠ 0 from fun e => h (Fin.ext e)]
  simp only [he, Finset.prod_mul_distrib]
  simp

private theorem cancel_scale (N B W S T D : ℕ)
    (h : (N * (B * W)) * (S * T) ≤ 3 * W * (D * T)) (hp : 0 < W * T) :
    N * (S * B) ≤ 3 * D := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (N * (B * W)) * (S * T) := by ac_rfl
    _ ≤ 3 * W * (D * T) := h
    _ = _ := by ac_rfl

/-- Cancel the common powers of the prime before evaluating the exact integer bound. -/
theorem contact_number (p : ℕ) (hp : 0 < p) (N : ℕ)
    (h : (N * (∏ i, bWt p i)) * (s * p^21)^22 ≤ (∏ i, cWt p i) * (d * p^21)^22) :
    N ≤ 3002700430423764826139892154305384059 := by
  have hb : ∏ i, bWt p i = weights 21 * ∏ i : Fin 22, p ^ i.val := by
    unfold bWt
    rw [Finset.prod_mul_distrib, prod_weights]
  rw [hb, prod_c, Nat.mul_pow, Nat.mul_pow] at h
  have hm : 0 < (∏ i : Fin 22, p ^ i.val) * (p ^ 21) ^ 22 :=
    Nat.mul_pos (Finset.prod_pos (fun _ _ => Nat.pow_pos hp))
    (Nat.pow_pos (Nat.pow_pos hp))
  have hw : 0 < weights 21 := by decide +kernel
  rw [← check.2.2.2.2, Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos check.1) hw)]
  exact cancel_scale N (weights 21) _ (s^22) _ (d^22) h hm

end Buchi.S10
