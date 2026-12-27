import ParamScaleClear

/-! The axes and the actual nonzero point certify independent differences. -/

open MvPolynomial Buchi.S4
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S3.Param
variable {F : Binary} {n : ℕ} {X Z : ℤ}

theorem overDegree (F : Binary) : (overKA F).totalDegree = F.totalDegree := by
  unfold overKA totalDegree
  rw [support_map_of_injective _ (algebraMap ℤ AlgebraicNumbers).injective_int]

private theorem topTerm (x y : ℤ) (h : eval ![x,y] (homogeneousComponent n F) ≠ 0) :
    ∃ i : SampleIndex n, F.coeff i.val ≠ 0 ∧ i.val 0 + i.val 1 = n ∧
      x^(i.val 0) * y^(i.val 1) ≠ 0 := by
  rw [homogeneousComponent_apply, map_sum] at h
  obtain ⟨m,hm,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
  refine ⟨⟨m,hd.le⟩,mem_support_iff.mp hm,?_,?_⟩
  · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two] at he
    exact right_ne_zero_of_mul he

private theorem lowerTerm (hd : F.totalDegree = n) (he : eval ![X,Z] F = 0)
    (hm : eval ![X,Z] (homogeneousComponent n F) ≠ 0) :
    ∃ k : SampleIndex n, F.coeff k.val ≠ 0 ∧ k.val 0 + k.val 1 < n := by
  by_contra h
  have hs : homogeneousComponent n F = F := by
    ext m
    rw [coeff_homogeneousComponent]
    split
    · rfl
    · rename_i hn
      by_contra hc
      have h' : F.coeff m ≠ 0 := Ne.symm hc
      have hd' : m.degree ≤ n := (le_totalDegree (mem_support_iff.mpr h')).trans hd.le
      have ht := lt_of_le_of_ne hd' hn
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at ht
      exact h ⟨⟨m,hd'⟩,h',ht⟩
  exact hm (by rw [hs, he])

theorem independentSupport (hd : F.totalDegree = n)
    (ha : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → eval ![x,y] (homogeneousComponent n F) ≠ 0)
    (he : eval ![X,Z] F = 0) (hz : Z ≠ 0) :
    ∃ i j k : SampleIndex n, F.coeff i.val ≠ 0 ∧ F.coeff j.val ≠ 0 ∧
      F.coeff k.val ≠ 0 ∧ independent i j k := by
  obtain ⟨i,hi,di,xi⟩ := topTerm 1 0 (ha 1 0 (.inl one_ne_zero))
  obtain ⟨j,hj,dj,xj⟩ := topTerm 0 1 (ha 0 1 (.inr one_ne_zero))
  obtain ⟨k,hk,dk⟩ := lowerTerm hd he (ha X Z (.inr hz))
  have hi' : i.val 1 = 0 := by
    by_contra h
    exact xi (by rw [zero_pow h, mul_zero])
  have hj' : j.val 0 = 0 := by
    by_contra h
    exact xj (by rw [zero_pow h, zero_mul])
  refine ⟨i,j,k,hi,hj,hk,?_⟩
  unfold independent delta
  rw [hi', hj', show i.val 0 = n by omega, show j.val 1 = n by omega]
  push_cast
  have hp : 0 < (n:ℤ) * (n - k.val 0 - k.val 1) :=
    mul_pos (by omega) (by omega)
  intro h
  linarith

#print axioms independentSupport
end Buchi.S3.Param
