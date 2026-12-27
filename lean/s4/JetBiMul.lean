import JetBiBound

open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR.JD

private theorem shortMul {R : Type} [CommRing R] {d : ℕ} (f g : R[X])
    (hd : f.natDegree ≤ d) (i : ℕ) :
    (f*g).coeff i = ∑ a ∈ Finset.range (min i d + 1), f.coeff a * g.coeff (i-a) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
  intro a ha hn
  rw [Finset.mem_range] at ha hn
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < a by omega),zero_mul]

variable {K : Type} [Field K] [NumberField K]

theorem shortSum (p : Place K) {i d : ℕ} (f : ℕ → K) {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ j, v p (f j) ≤ A) :
    v p (∑ j ∈ Finset.range (min i d + 1), f j) ≤ conv p d * A := by
  rw [conv]
  split
  · refine ((v p).sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (min_le_right _ _)) le_rfl) ha
  · rename_i he
    rw [one_mul]
    have hs : (Finset.range (min i d + 1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    exact ((ultra p (Bool.eq_false_iff.mpr he)).apply_sum_le_sup hs).trans
      (Finset.sup'_le _ _ (fun j _ => h j))

theorem biMul {d e : ℕ} {A B : ℝ} (p : Place K) (f g : K[X][X])
    (hd : f.natDegree ≤ d) (he : ∀ i, (f.coeff i).natDegree ≤ e)
    (ha : ∀ i j, v p ((f.coeff i).coeff j) ≤ A)
    (hb : ∀ i j, v p ((g.coeff i).coeff j) ≤ B) (i j : ℕ) :
    v p (((f*g).coeff i).coeff j) ≤ (conv p d * conv p e) * (A*B) := by
  have hA := ((v p).nonneg _).trans (ha 0 0)
  have hB := ((v p).nonneg _).trans (hb 0 0)
  rw [shortMul f g hd,finsetSum_coeff,mul_assoc (conv p d)]
  apply shortSum p _ (mul_nonneg (zero_le_one.trans (conv_one p _)) (mul_nonneg hA hB))
  intro a
  rw [shortMul _ _ (he a)]
  apply shortSum p _ (mul_nonneg hA hB)
  intro b
  rw [map_mul]
  exact mul_le_mul (ha a b) (hb _ _) ((v p).nonneg _) hA

#print axioms biMul
end Buchi.S4.Window.NF.RR.JD
