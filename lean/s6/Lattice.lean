import LatticeContact
import LatticeSavings

/-! §6 (6.3): pointwise comparison and summing over positive-slot arrays. -/

namespace Buchi.S6.Lattice
noncomputable section

def W (C L b X Y : ℝ) : ℝ :=
  D0 C X Y - 5 * D1 C L X Y + S C L X Y -
    ∑ i : Fin 5, D2 C L b X (H L b Y i.val)

variable {C L b d X Y : ℝ}

theorem lattice_bound (hd : 1 ≤ d) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (hl : L ≤ C) :
    d ^ 2 * W C L b X Y - 10 * (2 * C + 1) * d +
      (∑ _ : Fin 5, (low C L d X Y : ℝ)) +
      (∑ i : Fin 5, (contactCost C L b d X Y i.val : ℝ)) ≤
    (total C d X Y : ℝ) + ∑ i : Fin 5, (stageSavings C L d X Y i.val : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hs := savings_lower (C := C) (L := L) (X := X) (Y := Y) hd0
  rw [savings, Nat.cast_sum] at hs
  have hq := Finset.sum_le_sum (s := Finset.univ) fun i : Fin 5 => fun _ =>
    contact_upper (b := b) (X := X) (i := i.val) hd hY hL hl (Nat.le_of_lt_succ i.isLt)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hq
  rw [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hs, hq, low_upper hd hX hY hL hl,
    total_lower (C := C) (X := X) (Y := Y) hd0]

end
end Buchi.S6.Lattice
