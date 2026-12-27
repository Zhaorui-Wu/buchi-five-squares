import MomentCost

open Polynomial
namespace Buchi.S11

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

/-- Normalize before evaluating, so the lower terms are indexed by the
    original degree even if the evaluation map has a kernel. -/
theorem normalize_leading {P : ℕ} (A : k[X]) (ha : A ≠ 0) (x : S)
    (σ : S →+* S[X]) (h : k[X] →+* S)
    (hC : ∀ b : k, h (C b) = algebraMap k S b) (hX : h X = x)
    (dx : (σ x).natDegree ≤ P)
    (hσ : ∀ b : k, (σ (algebraMap k S b)).natDegree ≤ 0)
    (w : S → ℝ) (hw : CostBound k w) (wx : 1 ≤ w x) :
    ∃ (c : k) (Z : S), c ≠ 0 ∧ algebraMap k S c * h A = x ^ A.natDegree + Z ∧
      (σ Z).natDegree ≤ A.natDegree*P ∧
      (0 < A.natDegree → w Z ≤ (A.natDegree : ℝ)*w x - 1) ∧
      (A.natDegree = 0 → Z = 0) := by
  let c := A.leadingCoeff⁻¹
  let t (i : ℕ) := algebraMap k S (c * A.coeff i) * x^i
  have hl := leadingCoeff_ne_zero.mpr ha
  have ht : algebraMap k S c * h A = ∑ i ∈ Finset.range (A.natDegree+1), t i := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [t, map_mul, hC, map_pow, hX, mul_assoc]
  refine ⟨c, ∑ i ∈ Finset.range A.natDegree, t i, inv_ne_zero hl, ?_, ?_, ?_, ?_⟩
  · have htop : c * A.coeff A.natDegree = 1 := inv_mul_cancel₀ hl
    rw [ht, Finset.sum_range_succ, add_comm]
    simp only [t, htop, map_one, one_mul]
  · rw [map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [show t i = _ from rfl, map_mul, map_pow]
    refine (natDegree_mul_le_of_le (hσ _) (natDegree_pow_le_of_le i dx)).trans ?_
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (Finset.mem_range.mp hi).le
  · intro hd
    have hd' : 1 ≤ (A.natDegree : ℝ) := by exact_mod_cast hd
    apply hw.sum_le _ _ (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hd' wx))
    intro i hi
    have hi' : (i : ℝ)+1 ≤ A.natDegree := by exact_mod_cast Finset.mem_range.mp hi
    refine (hw.mul_le _ _).trans ((add_le_add (hw.scalar_le _)
      (hw.pow_le i (le_refl (w x)))).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hi' (hw.nonneg x)]
  · intro hd
    simp [hd]

#print axioms normalize_leading
end Buchi.S11
