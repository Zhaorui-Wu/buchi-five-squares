import TraceFromRRDivisor

/-! Clearing one vector of rational coefficients only costs its projective
height. In particular, the size of the splitting field and the number of
coordinates do not enter the estimate. -/
open scoped nonZeroDivisors
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K J : Type} [Field K] [NumberField K] [Fintype J]

theorem clearPrimitive {x : J → ℚ} (hx : x ≠ 0) :
    ∃ (z : J → ℤ) (d : ℚ), d ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      ∀ i, (z i : ℚ) = d * x i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ x
  have hd : (b.val:ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have h (i : J) : ∃ c : ℤ, (c:ℚ) = (b.val:ℚ) * x i := by
    obtain ⟨c,hc⟩ := hb i
    exact ⟨c, by simpa only [eq_intCast, zsmul_eq_mul] using hc⟩
  choose w hw using h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hwj : w j ≠ 0 := by
    intro he
    apply mul_ne_zero hd hj
    rw [← hw,he,Int.cast_zero]
  let g := Finset.univ.gcd w
  have hg : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨j,Finset.mem_univ _,hwj⟩
  have hg' : (g:ℚ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨z,hz,hgcd⟩ := Finset.extract_gcd w (Finset.univ_nonempty_iff.mpr ⟨j⟩)
  refine ⟨z,(b.val:ℚ)/g,div_ne_zero hd hg',hgcd,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hg',← hw,hz i (Finset.mem_univ i),Int.cast_mul,mul_comm]
  
private theorem finite_unit {z : J → ℤ} (hz : Finset.univ.gcd z = 1)
    (p : Place K) (hp : arch p = false) : ∃ i, 1 ≤ v p (z i : K) := by
  have hv := ultra p hp
  have H (n : ℤ) : v p (n : K) ≤ 1 :=
    hv.apply_intCast_le_one (map_zero_le (v p) 1) (map_one (v p)) (map_neg_eq_map (v p))
  have : Nonempty J := by
    by_contra! hem
    have hzero : Finset.univ.gcd z = 0 := Finset.gcd_eq_zero_iff.mpr (by simp)
    exact one_ne_zero (hz.symm.trans hzero)
  obtain ⟨f,hf⟩ := Finset.gcd_eq_sum_mul .univ z
  have h := congrArg (fun n : ℤ => v p (n : K)) hf
  simp only [hz,Int.cast_one,map_one,Int.cast_sum,Int.cast_mul] at h
  have h' := h.trans_le hv.apply_sum_univ_le
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v p ((z i:K) * (f i:K)))
  rw [← hi,map_mul] at h'
  exact ⟨i,h'.trans (mul_le_of_le_one_right ((v p).nonneg _) (H _))⟩

theorem primitive_bound {z : J → ℤ} (hz : Finset.univ.gcd z = 1)
    {d : K} (hd : d ≠ 0) {u : Place K → ℝ} {H : ℝ} (hu : Effective u H)
    (hb : ∀ p i, v p (d * (z i:K)) ≤ u p) (j : J) : |(z j:ℝ)| ≤ Real.exp H := by
  by_cases hj : z j = 0
  · rw [hj,Int.cast_zero,abs_zero]
    exact (Real.exp_pos _).le
  have hj' : 0 < |(z j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hloc (p : Place K) :
      Real.log (v p d) + (if arch p then (1:ℝ) else 0) * Real.log |(z j:ℝ)| ≤ Real.log (u p) := by
    have hpos : 0 < v p d := (v p).pos hd
    cases ha : arch p with
    | false =>
      obtain ⟨i,hi⟩ := finite_unit hz p ha
      simp only [Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
      apply Real.log_le_log hpos
      exact (le_mul_of_one_le_right hpos.le hi).trans (by rw [← map_mul]; exact hb p i)
    | true =>
      simp only [↓reduceIte,one_mul]
      rw [← Real.log_mul hpos.ne' hj'.ne']
      apply Real.log_le_log (mul_pos hpos hj')
      have h : v p (z j : K) = |(z j : ℝ)| := by
        rw [arch_norm p ha,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      rw [← h,← map_mul]
      exact hb p j
  obtain ⟨s,hs,_⟩ := cover (fun _ : Unit => d) d 0
  have hsum := (Finset.sum_le_sum fun p (_ : p ∈ packet s) =>
    mul_le_mul_of_nonneg_left (hloc p) (weight_nonneg p)).trans (hu.mass s)
  rw [(Real.log_le_iff_le_exp hj').symm]
  simpa only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,
    normalized,formula d hd hs,zero_add,one_mul] using hsum

#print axioms primitive_bound
end Buchi.S4.Window.NF.RR
