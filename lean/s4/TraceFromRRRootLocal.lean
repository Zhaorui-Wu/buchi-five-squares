import TraceFromRRDivisor

open NumberField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K E : Type} [Field K] [NumberField K] [Field E] [Algebra E K]

/-- Keep the leading coefficient in the local inequality. Its logarithm
will cancel globally, so there is no need to invert it integrally. -/
theorem rootLocal (p : Place K) {f : Polynomial E} {z : K} {H : ℝ}
    (hH : 1 ≤ H) (hf : f ≠ 0) (hz : Polynomial.aeval z f = 0)
    (hc : ∀ i, v p (algebraMap E K (f.coeff i)) ≤ H) :
    max 1 (v p z) * v p (algebraMap E K f.leadingCoeff) ≤ conv p f.natDegree * H := by
  by_cases h : v p z ≤ 1
  · rw [max_eq_left h,one_mul]
    exact (hc f.natDegree).trans (le_mul_of_one_le_left (zero_le_one.trans hH) (conv_one _ _))
  have h₁ := le_of_not_ge h
  rw [max_eq_right h₁]
  rw [Polynomial.aeval_def,eval₂_eq_sum_range,Finset.sum_range_succ] at hz
  have hn : 0 < f.natDegree := by
    by_contra! he
    have h₀ := Nat.eq_zero_of_le_zero he
    have hh := leadingCoeff_ne_zero.mpr hf
    rw [leadingCoeff,h₀] at hh
    rw [h₀,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,mul_one] at hz
    exact (_root_.map_ne_zero _ |>.mpr hh) hz
  let b := fun i => algebraMap E K (f.coeff i)*z^i
  let s := Finset.range f.natDegree
  let t := v p z ^ (f.natDegree-1)
  have ht : 0 < t := pow_pos (zero_lt_one.trans_le h₁) _
  have hb (i) (hi : i ∈ s) : v p (b i) ≤ H*t := by
    unfold b
    rw [map_mul,map_pow]
    have := Finset.mem_range.mp hi
    exact mul_le_mul (hc i) (pow_le_pow_right₀ h₁ (by omega))
      (pow_nonneg ((v p).nonneg _) _) (zero_le_one.trans hH)
  have hs : v p (∑ i ∈ s, b i) ≤ conv p f.natDegree * H * t := by
    rw [mul_assoc,conv]
    split
    · apply ((v p).sum_le _ _).trans ((Finset.sum_le_sum hb).trans _)
      rw [Finset.sum_const,nsmul_eq_mul,show s.card = f.natDegree from Finset.card_range _]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (zero_le_one.trans hH) ht.le)
    · rename_i he
      rw [one_mul]
      exact ((ultra p (Bool.eq_false_iff.mpr he)).apply_sum_le_sup
        (show s.Nonempty from ⟨0,Finset.mem_range.mpr hn⟩)).trans (Finset.sup'_le _ _ hb)
  apply (mul_le_mul_iff_left₀ ht).mp
  refine le_trans (le_of_eq ?_) hs
  change _ = v p (∑ i ∈ Finset.range f.natDegree, algebraMap E K (f.coeff i) * z^i)
  rw [eq_neg_of_add_eq_zero_left hz,map_neg_eq_map,map_mul,map_pow,mul_comm (v p z),
    mul_assoc,show v p z * t = v p z ^ f.natDegree by
      unfold t; rw [← pow_succ',Nat.sub_add_cancel hn]]
  rfl

#print axioms rootLocal
end Buchi.S4.Window.NF.RR
