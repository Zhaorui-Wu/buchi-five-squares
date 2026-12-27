import JetEquation

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- All local coefficient maxima have just the joint affine height. -/
theorem effectiveTuple {I : Type} [Fintype I] (g : I → K) :
    Effective (fun a => localMax (affine g) (v a)) (tuple g) := by
  classical
  have h : affine g none = 1 := rfl
  refine ⟨fun a => one_le_localMax h _,?_⟩
  intro s
  obtain ⟨t,_,_,ht⟩ := cover (affine g) 0 0
  have hs : packet s ⊆ packet (s ∪ t) := by
    rintro (a|a) ha <;> simp [packet] at ha ⊢
    exact Or.inl ha
  have hm (i) : support (affine g i) ⊆ ((s ∪ t : Finset (FinitePlace K)) : Set _) :=
    fun a ha => Finset.mem_union_right _ (ht i ha)
  rw [tuple,← tupleHeight h hm]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ =>
    mul_nonneg (weight_nonneg a) (Real.log_nonneg (one_le_localMax h _))

/-- Uniform Cauchy bound for a monic relation, with no degree loss. At
    finite places the coefficient maximum itself suffices. -/
theorem monicJetBound (a : Place K) (c : Fin n → K) {z : K} {H : ℝ}
    (hH : 1 ≤ H) (hc : ∀ i, v a (c i) ≤ H)
    (hz : z^n + ∑ i : Fin n, c i * z^i.val = 0) :
    v a z ≤ H * archOnly K (Real.log 3) a := by
  have hpow : v a z ^ n = v a (∑ i : Fin n, c i * z^i.val) := by
    rw [← map_pow,eq_neg_of_add_eq_zero_left hz,map_neg_eq_map]
  have hpos := zero_lt_one.trans_le hH
  rw [archOnly,Real.exp_log (by norm_num : (0:ℝ) < 3)]
  split
  · by_contra! h
    have h₁ : 0 < v a z - 1 := by linarith
    have ht : v a z ^ n ≤ H * ∑ i ∈ Finset.range n, v a z ^ i := by
      rw [hpow,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      apply ((v a).sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul,map_pow]
      exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg ((v a).nonneg _) _)
    have hm := mul_le_mul_of_nonneg_right ht h₁.le
    rw [mul_assoc H,geom_sum_mul] at hm
    have hh := mul_le_mul_of_nonneg_left (show H ≤ v a z - 1 by linarith)
      (pow_nonneg ((v a).nonneg z) n)
    linarith only [hm,hh,hpos]
  · rename_i ha
    rw [mul_one]
    by_contra! h
    have hn : 0 < n := by
      by_contra! hn
      have : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      simp at hz
    have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := (ultra a (Bool.eq_false_iff.mpr ha)).finset_image_add_of_nonempty
      (g := fun j => c j * z^j.val) hs
    rw [← hpow,map_mul,map_pow] at hi
    have ht := mul_lt_mul_of_pos_right ((hc i).trans_lt h) (pow_pos (hpos.trans h) i.val)
    rw [← pow_succ'] at ht
    exact (hi.trans_lt ht).not_ge (pow_le_pow_right₀ (hH.trans h.le) i.isLt)

variable {E : IntermediateField ℚ AA} [Algebra E K] {b : Row K} {p : Fin n → Polynomial E}

omit [NumberField K] in
theorem Row.LocalEquation.at_zero (h : b.LocalEquation p) (he : 0 < b.e) :
    PowerSeries.constantCoeff b.ordinate ^ n + ∑ i : Fin n,
      (localPlane p b.origin i).coeff 0 * PowerSeries.constantCoeff b.ordinate ^ i.val = 0 := by
  have hx (P : Polynomial K) : PowerSeries.constantCoeff
      (Polynomial.aeval (PowerSeries.X^b.e) P) = P.coeff 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add,map_add,hP,hQ,coeff_add]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      cases i <;> simp [he.ne']
  unfold Row.LocalEquation at h
  simpa only [map_add,map_sum,map_mul,map_pow,map_zero,hx] using
    congrArg PowerSeries.constantCoeff h

theorem Row.LocalEquation.constant (h : b.LocalEquation p) (he : 0 < b.e) :
    ∃ u : Place K → ℝ, Effective u (localPlaneHeight p b.origin + Real.log 3) ∧
      ∀ a, v a (PowerSeries.coeff 0 b.ordinate) ≤ u a := by
  let g := fun i : Fin n × Fin (B+1) => (localPlane p b.origin i.1).coeff i.2.val
  have hU := effectiveTuple g
  refine ⟨_,hU.mul (effectiveArch (K := K) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))),?_⟩
  intro a
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact monicJetBound a (fun i => (localPlane p b.origin i).coeff 0) (hU.one a)
    (fun i => le_localMax (affine g) (v a) (some (i,0))) (h.at_zero he)

#print axioms Row.LocalEquation.constant
end Buchi.S4.Window.NF.RR
