import LatticeArrays
import LatticeTail
import Lattice

/-! §6: turn a signed mean and tail estimate on positive-slot arrays into
the strict rank gap on the actual 44-slot source. -/

namespace Buchi.S6.Lattice
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def lowCount (_ : Fin 5) : ℕ :=
  ∑ a ∈ arrays p, low 54 10.83 (mesh p) (X p a) (Y p a)

def savedCount (i : Fin 5) : ℕ :=
  ∑ a ∈ arrays p, stageSavings 54 10.83 (mesh p) (X p a) (Y p a) i.val

def costCount (i : Fin 5) : ℕ :=
  ∑ a ∈ arrays p, contactCost 54 10.83 (0.801880 * 27) (mesh p) (X p a) (Y p a) i.val

def signedSum : ℝ :=
  ∑ a ∈ arrays p, W 54 10.83 (0.801880 * 27) (X p a) (Y p a)

theorem bad_upper :
    ((badSet p).ncard : ℝ) ≤ (discarded p).card * (1460 * mesh p ^ 2) := by
  rw [bad_count, Nat.cast_sum]
  refine (Finset.sum_le_sum (s := discarded p)
    (fun a _ => total_upper (mesh_large p) (X_nonneg p a) (Y_nonneg p a))).trans ?_
  simp

theorem signed_lower :
    mesh p ^ 2 * signedSum p - (arrays p).card * (1090 * mesh p) +
      ((∑ i, lowCount p i : ℕ) : ℝ) + ((∑ i, costCount p i : ℕ) : ℝ) ≤
      ((contactSet p).ncard : ℝ) + ((∑ i, savedCount p i : ℕ) : ℝ) := by
  have h := Finset.sum_le_sum (s := arrays p) (fun a _ =>
    lattice_bound (C := 54) (L := 10.83) (b := 0.801880 * 27)
      (by linarith [mesh_large p] : 1 ≤ mesh p) (X_nonneg p a) (Y_nonneg p a)
      (by norm_num) (by norm_num))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, show (10 : ℝ) * (2 * 54 + 1) = 1090 by norm_num] at h
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm (1090 : ℝ)] at h
  unfold lowCount costCount savedCount signedSum
  rw [contact_count, Finset.sum_comm (s := Finset.univ) (t := arrays p),
    Finset.sum_comm (s := Finset.univ) (t := arrays p),
    Finset.sum_comm (s := Finset.univ) (t := arrays p)]
  simp only [Nat.cast_sum]
  exact h

/-- The source/kernel comparison requires only this unnormalised signed margin. -/
theorem gap_of_margin
    (h : (discarded p).card * (1460 * mesh p ^ 2) + (arrays p).card * (1090 * mesh p) <
      mesh p ^ 2 * signedSum p) :
    (∑ i, lowCount p i) + (∑ i, costCount p i) + (badSet p).ncard <
      (contactSet p).ncard + ∑ i, savedCount p i := by
  have ht : ((∑ i, lowCount p i : ℕ) : ℝ) + ((∑ i, costCount p i : ℕ) : ℝ) +
      (badSet p).ncard < ((contactSet p).ncard : ℝ) + ((∑ i, savedCount p i : ℕ) : ℝ) := by
    linarith only [h, bad_upper p, signed_lower p]
  exact_mod_cast ht

/-- The two probabilistic estimates are isolated from all lattice effects. -/
theorem gap
    (hmean : (2762969 / 10 ^ 9 - 1 / 10 ^ 40 : ℝ) * (arrays p).card ≤ signedSum p)
    (htail : (1460 : ℝ) * (discarded p).card ≤ (2458748 / 10 ^ 9 : ℝ) * (arrays p).card) :
    (∑ i, lowCount p i) + (∑ i, costCount p i) + (badSet p).ncard <
      (contactSet p).ncard + ∑ i, savedCount p i := by
  apply gap_of_margin
  have h1 := mul_le_mul_of_nonneg_left hmean (sq_nonneg (mesh p))
  have h2 := mul_le_mul_of_nonneg_left htail (sq_nonneg (mesh p))
  have h3 : 1090 < (2762969 / 10 ^ 9 - 1 / 10 ^ 40 - 2458748 / 10 ^ 9 : ℝ) * mesh p := by
    linarith only [mesh_huge p]
  have h4 := mul_lt_mul_of_pos_right h3 (mul_pos (arrays_pos p) (mesh_pos p))
  linarith only [h1, h2, h4]

#print axioms gap
end
end Buchi.S6.Lattice
