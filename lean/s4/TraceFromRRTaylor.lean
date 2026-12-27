import TraceFromRRRoot

open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K]

private theorem binomialLocal (p : Place K) {i k : ℕ} (hi : i ≤ k) (j : ℕ) :
    v p (i.choose j : K) ≤ archOnly K k p := by
  unfold archOnly
  split
  · rename_i ha
    have he : v p (i.choose j : K) = (i.choose j:ℝ) := by
      simpa using arch_norm p ha (i.choose j : ℤ)
    rw [he]
    apply (Nat.cast_le.mpr (Nat.choose_le_two_pow i j)).trans
    rw [Nat.cast_pow,Nat.cast_ofNat]
    apply le_trans _ (Real.exp_le_exp.mpr (Nat.cast_le.mpr hi))
    rw [← mul_one (i:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
  · rename_i ha
    have h : v p ((i.choose j : ℤ) : K) ≤ 1 := (ultra p (Bool.eq_false_iff.mpr ha)).apply_intCast_le_one
      (map_zero_le (v p) 1) (map_one (v p)) (map_neg_eq_map (v p))
    simpa using h

theorem taylorLocal (p : Place K) (f : Polynomial K) {k : ℕ} {H : ℝ}
    (hd : f.natDegree ≤ k) (hc : ∀ i, v p (f.coeff i) ≤ H) (α : K) (j : ℕ) :
    v p ((taylor α f).coeff j) ≤
      conv p k * (archOnly K k p * H * max 1 (v p α)^k) := by
  let g := hasseDeriv j f
  have hg : g.natDegree < k+1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le ..).trans ((Nat.sub_le _ _).trans hd))
  have hp : 0 ≤ H := ((v p).nonneg _).trans (hc 0)
  have ht := zero_le_one.trans ((effectiveArch (K := K) (Nat.cast_nonneg k)).one p)
  have hx : 0 ≤ max 1 (v p α) := zero_le_one.trans (le_max_left _ _)
  let C := archOnly K k p * H * max 1 (v p α)^k
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg ht hp) (pow_nonneg hx _)
  have hb (i) (hi : i ∈ Finset.range (k+1)) : v p (g.coeff i * α^i) ≤ C := by
    unfold g
    rw [hasseDeriv_coeff]
    by_cases h : i+j ≤ k
    · rw [map_mul,map_mul,map_pow]
      exact mul_le_mul (mul_le_mul (binomialLocal p h j) (hc _) ((v p).nonneg _) ht)
        ((pow_le_pow_left₀ ((v p).nonneg _) (le_max_right 1 _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
        (pow_nonneg ((v p).nonneg _) _) (mul_nonneg ht hp)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge h)),mul_zero,zero_mul,map_zero]
    exact hC
  rw [taylor_coeff,eval_eq_sum_range' hg,conv]
  split
  · apply ((v p).sum_le _ _).trans ((Finset.sum_le_sum hb).trans _)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  · rename_i ha
    rw [one_mul]
    have hs : (Finset.range (k+1)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact ((ultra p (Bool.eq_false_iff.mpr ha)).apply_sum_le_sup hs).trans
      (Finset.sup'_le _ _ hb)

#print axioms taylorLocal
end Buchi.S4.Window.NF.RR
