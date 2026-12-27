import PlaceNumberField

open NumberField
open PowerSeries (coeff coeff_mul)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

/-- Archimedean convolution cost at a truncation order k. -/
def conv (p : Place K) (k : ℕ) : ℝ := if arch p then (k:ℝ)+1 else 1

theorem conv_one (p : Place K) (k : ℕ) : 1 ≤ conv p k := by
  unfold conv
  split
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_rfl

/-- A product of jets costs only one convolution factor at infinity
and none elsewhere. No summation of global heights of the terms. -/
theorem convBound (p : Place K) {z y : PowerSeries K} {U V : ℝ}
    (hz : ∀ r ≤ k, v p (coeff r z) ≤ U) (hy : ∀ r ≤ k, v p (coeff r y) ≤ V)
    (r : ℕ) (hr : r ≤ k) : v p (coeff r (z*y)) ≤ conv p k * (U*V) := by
  have hu := (v p).nonneg _ |>.trans (hz 0 (Nat.zero_le _))
  have hv := (v p).nonneg _ |>.trans (hy 0 (Nat.zero_le _))
  have ht (t : ℕ × ℕ) (h : t ∈ Finset.HasAntidiagonal.antidiagonal r) :
      v p (coeff t.1 z * coeff t.2 y) ≤ U*V := by
    rw [map_mul]
    have he : t.1+t.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    exact mul_le_mul (hz _ (by omega)) (hy _ (by omega)) ((v p).nonneg _) hu
  rw [coeff_mul,conv]
  split
  · apply ((v p).sum_le _ _).trans ((Finset.sum_le_sum ht).trans _)
    rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hr) le_rfl)
      (mul_nonneg hu hv)
  · rename_i he
    rw [one_mul]
    have hs : (Finset.HasAntidiagonal.antidiagonal r).Nonempty :=
      ⟨(r,0),Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero _)⟩
    exact ((ultra p (Bool.eq_false_iff.mpr he)).apply_sum_le_sup hs).trans
      (Finset.sup'_le _ _ ht)

#print axioms convBound
end Buchi.S4.Window.NF.RR
