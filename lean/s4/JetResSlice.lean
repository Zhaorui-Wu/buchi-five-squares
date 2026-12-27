import JetRes
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

private theorem coeff_mul {j : ℕ} (f : K[X]) (h : ∀ i < j, f.coeff i = 0)
    (z : PowerSeries K) :
    PowerSeries.coeff j ((f : PowerSeries K) * z) = f.coeff j * z.constantCoeff := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (j,0)]
  · simp only [Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨r,s⟩ hrs hne
    have ht : r + s = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hrs
    have hr : r < j := by
      by_contra! hc
      exact hne (Prod.ext (by omega) (by omega))
    rw [Polynomial.coeff_coe,h r hr,zero_mul]
  · simp

theorem jet_slice {R : K[X][X]} (hR : R ≠ 0) (hd : R.natDegree ≤ n)
    (z : PowerSeries K) (hz : R.eval₂ coeToPowerSeries.ringHom z = 0) :
    ∃ (j : ℕ) (q : K[X]), q ≠ 0 ∧ q.natDegree ≤ n ∧
      (∀ i, q.coeff i = (R.coeff i).coeff j) ∧ q.eval z.constantCoeff = 0 := by
  classical
  have h : ∃ j, ∃ i, (R.coeff i).coeff j ≠ 0 := by
    by_contra! hs
    apply hR
    ext i j
    simp [hs]
  let j := Nat.find h
  let q : K[X] := ∑ i ∈ Finset.range (R.natDegree + 1),
    C ((R.coeff i).coeff j) * X ^ i
  have hc (i) : q.coeff i = (R.coeff i).coeff j := by
    unfold q
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
    split
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (p := R) (n := i) (by omega),coeff_zero]
  refine ⟨j,q,?_,?_,hc,?_⟩
  · obtain ⟨i,hi⟩ := Nat.find_spec h
    intro hq
    exact hi ((hc i).symm.trans (by simp [hq]))
  · refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
    rw [hc,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]
  · rw [eval₂_eq_sum_range] at hz
    have hm := congrArg (PowerSeries.coeff j) hz
    rw [map_sum,map_zero] at hm
    unfold q
    rw [eval_finsetSum,← hm]
    apply Finset.sum_congr rfl
    intro i _
    have he (r : ℕ) (hr : r < j) : (R.coeff i).coeff r = 0 :=
      by_contra fun hn => Nat.find_min h hr ⟨i,hn⟩
    rw [coeToPowerSeries.ringHom_apply,coeff_mul _ he,map_pow,eval_mul,eval_C,
      eval_pow,eval_X]

#print axioms jet_slice
end
end Buchi.S4.Window.NF.RR.JD
