import BoxBase
open IsLocalRing

namespace Buchi.S9
variable {ι K : Type*} [Fintype ι] [Field K]

namespace BoxInfinity

/-- Replace the valuation by its D-th power so all comparisons are
    integral, without extracting roots in the value group. -/
noncomputable def powerVal (V : ValuationSubring K) (D : ℕ) (hD : D ≠ 0) :
    Valuation K V.ValueGroup where
  toFun t := V.valuation t ^ D
  map_zero' := by rw [map_zero,zero_pow hD]
  map_one' := by rw [map_one,one_pow]
  map_mul' u v := by rw [map_mul,mul_pow]
  map_add_le_max' u v := by
    rcases V.valuation.map_add' u v with h|h
    · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h _)
    · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h _)

/-- Raising to a positive integral power preserves strict smallness
    of an additive error at the corresponding powered scale. -/
theorem power_error {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) (x y : K) (M : Γ) (hM : 0 < M)
    (hx : ν x ≤ M) (he : ν (y-x) < M) (n : ℕ) :
    ν (y^n - x^n) < M^n := by
  have hy : ν y ≤ M := by
    simpa only [sub_add_cancel] using ν.map_add_le he.le hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y^(n+1) - x^(n+1) = (y^n - x^n)*y + x^n*(y-x) by ring, pow_succ]
    apply ν.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt
        (mul_lt_mul_of_pos_right ih hM)
    · rw [map_mul,map_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hx _) zero_le).trans_lt
        (mul_lt_mul_of_pos_left he (pow_pos hM _))

/-- The low-weight tail remains strictly below the pivot after
    raising each coordinate to its own leading exponent. -/
theorem strict_error (V : ValuationSubring K) (a w : ι → ℕ) (D : ℕ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, a i * w i = D)
    (x y : ι → K) (k : ι) (hmax : 1 < V.valuation (x k ^ a k))
    (hk : ∀ i, V.valuation (x i ^ a i) ≤ V.valuation (x k ^ a k))
    (T : ι → Finset (ι → ℕ)) (c : ι → (ι → ℕ) → K)
    (hc : ∀ i, ∀ b ∈ T i, c i b ∈ V)
    (hw : ∀ i, ∀ b ∈ T i, W w b < w i)
    (hy : ∀ i, y i = x i + ∑ b ∈ T i, c i b * ∏ j, x j ^ b j) (i : ι) :
    V.valuation (y i ^ a i - x i ^ a i) < V.valuation (x k ^ a k) := by
  let M := V.valuation (x k ^ a k)
  have hm : 0 < M := zero_lt_one.trans hmax
  by_cases hD : D = 0
  · have hwi : w i = 0 := (Nat.mul_eq_zero.mp ((hd i).trans hD)).resolve_left (ha i).ne'
    have ht : T i = ∅ := Finset.eq_empty_of_forall_notMem fun b hb =>
      (Nat.not_lt_zero _) ((hw i b hb).trans_eq hwi)
    rw [hy,ht,Finset.sum_empty,add_zero,sub_self,map_zero]
    exact hm
  let ν := powerVal V D hD
  have hx (j : ι) : ν (x j) ≤ M^(w j) := by
    change V.valuation (x j)^D ≤ _
    rw [← hd j, pow_mul, ← map_pow]
    exact pow_le_pow_left₀ zero_le (hk j) _
  have he : ν (y i - x i) < M^(w i) := by
    rw [hy,add_sub_cancel_left]
    apply ν.map_sum_lt' (pow_pos hm _)
    intro b hb
    have hcb : ν (c i b) ≤ 1 := by
      change V.valuation (c i b)^D ≤ 1
      exact pow_le_one₀ zero_le ((V.valuation_le_one_iff _).mpr (hc i b hb))
    rw [map_mul,map_prod]
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ hmax (hw i b hb))
    refine (mul_le_mul_of_nonneg_right hcb zero_le).trans ?_
    rw [one_mul,W, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => zero_le)
    intro j _
    rw [map_pow,pow_mul]
    exact pow_le_pow_left₀ zero_le (hx j) _
  have h := power_error ν _ _ _ (pow_pos hm _) (hx i) he (a i)
  rw [← pow_mul,mul_comm (w i),hd] at h
  exact lt_of_pow_lt_pow_left₀ D zero_le h

omit [Fintype ι] in
/-- Transfer a strict error at the pivot scale into equality in the
    residue field, allowing the numerator's reduction to vanish. -/
theorem ratios (V : ValuationSubring K) (X Y : ι → K) (k : ι)
    (hmax : 1 < V.valuation (X k))
    (hk : ∀ i, V.valuation (X i) ≤ V.valuation (X k))
    (he : ∀ i, V.valuation (Y i - X i) < V.valuation (X k)) :
    X k ≠ 0 ∧ Y k ≠ 0 ∧ V.valuation (Y k) = V.valuation (X k) ∧
    ∃ r s : ι → V, (∀ i, (r i : K) = X i / X k) ∧
      (∀ i, (s i : K) = Y i / Y k) ∧
      (∀ i, IsLocalRing.residue V (s i) = IsLocalRing.residue V (r i)) ∧
      r k = 1 ∧ s k = 1 := by
  have hp : 0 < V.valuation (X k) := zero_lt_one.trans hmax
  have hval := V.valuation.map_eq_of_sub_lt (he k)
  have hx : X k ≠ 0 := V.valuation.ne_zero_iff.mp hp.ne'
  have hy : Y k ≠ 0 := V.valuation.ne_zero_iff.mp (hp.trans_eq hval.symm).ne'
  have hb (i : ι) : V.valuation (X i / X k) ≤ 1 := by
    rw [V.valuation.map_div,div_le_one₀ hp]
    exact hk i
  have hb' (i : ι) : V.valuation (Y i / Y k) ≤ 1 := by
    rw [V.valuation.map_div,hval,div_le_one₀ hp]
    simpa only [sub_add_cancel] using V.valuation.map_add_le (he i).le (hk i)
  let r (i : ι) : V := ⟨X i / X k, V.mem_of_valuation_le_one _ (hb i)⟩
  let s (i : ι) : V := ⟨Y i / Y k, V.mem_of_valuation_le_one _ (hb' i)⟩
  refine ⟨hx,hy,hval,r,s,fun _ => rfl,fun _ => rfl,?_,
    Subtype.ext (div_self hx),Subtype.ext (div_self hy)⟩
  intro i
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
  change V.valuation (Y i / Y k - X i / X k) < 1
  rw [show Y i / Y k - X i / X k =
      ((Y i - X i) - (X i / X k) * (Y k - X k)) / Y k by field_simp; ring,
    V.valuation.map_div,hval,div_lt_one₀ hp]
  apply V.valuation.map_sub_lt (he i)
  rw [map_mul]
  apply (mul_le_mul_of_nonneg_right (hb i) zero_le).trans_lt
  rw [one_mul]
  exact he k

end BoxInfinity

/-- The unbounded branch of the box deformation. The pivot inverse
    is nonzero in V and zero in its residue field; the two systems
    of weighted ratios give identical residue coordinates. -/
theorem box_infinity (V : ValuationSubring K) (a w : ι → ℕ) (D : ℕ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, a i * w i = D)
    (x y : ι → K) (k : ι) (hu : ∃ i, x i ∉ V)
    (hk : ∀ i, V.valuation (x i ^ a i) ≤ V.valuation (x k ^ a k))
    (T : ι → Finset (ι → ℕ)) (c : ι → (ι → ℕ) → K)
    (hc : ∀ i, ∀ b ∈ T i, c i b ∈ V)
    (hw : ∀ i, ∀ b ∈ T i, W w b < w i)
    (hy : ∀ i, y i = x i + ∑ b ∈ T i, c i b * ∏ j, x j ^ b j) :
    x k ≠ 0 ∧ y k ≠ 0 ∧
    (∃ u : V, (u : K) = (y k)⁻¹ ∧ u ∈ maximalIdeal V ∧ u ≠ 0) ∧
    ∃ r s : ι → V, (∀ i, (r i : K) = x i ^ a i / x k ^ a k) ∧
      (∀ i, (s i : K) = y i ^ a i / y k ^ a k) ∧
      (∀ i, IsLocalRing.residue V (s i) = IsLocalRing.residue V (r i)) ∧
      r k = 1 ∧ s k = 1 := by
  obtain ⟨j,hj⟩ := hu
  have hmax : 1 < V.valuation (x k ^ a k) := by
    apply lt_of_lt_of_le _ (hk j)
    rw [map_pow]
    exact one_lt_pow₀ (lt_of_not_ge (mt (V.valuation_le_one_iff _).mp hj)) (ha j).ne'
  have he := BoxInfinity.strict_error V a w D ha hd x y k hmax hk T c hc hw hy
  obtain ⟨hx,hy',hv,hr⟩ := BoxInfinity.ratios V (fun i => x i ^ a i) (fun i => y i ^ a i)
    k hmax hk he
  have hy0 : y k ≠ 0 := fun h => hy' (by rw [h,zero_pow (ha k).ne'])
  refine ⟨fun h => hx (by rw [h,zero_pow (ha k).ne']),hy0,?_,hr⟩
  have hn : y k ∉ V := by
    intro h
    have hle := (V.valuation_le_one_iff _).mpr (pow_mem h (a k))
    exact hmax.not_ge (hv.symm.trans_le hle)
  have hm := V.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨hb,hμ⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
  exact ⟨⟨_,hb⟩,rfl,hμ,fun h => inv_ne_zero hy0 (congrArg Subtype.val h)⟩

#print axioms box_infinity
end Buchi.S9
