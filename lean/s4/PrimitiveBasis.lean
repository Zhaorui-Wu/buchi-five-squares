import PlaceVector

open NumberField Module

namespace Buchi.S4.Window.NF
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]

/-- A common archimedean house bound controls the *joint* normalized
affine height of the tuple. No factor of the number of entries arises. -/
theorem basisBound (b : A → K) {Y : ℝ} (hy : 0 ≤ Y)
    (ha : ∀ σ : K →+* ℂ, ∀ i, ‖σ (b i)‖ ≤ Real.exp Y)
    (hf : ∀ p : FinitePlace K, ∀ i, p (b i) ≤ 1) :
    Height.logHeight (fun i : Option A => i.elim 1 b) / finrank ℚ K ≤ Y := by
  classical
  let x : Option A → K := fun i => i.elim 1 b
  have hx : x none = 1 := rfl
  have hlocal (p : Place K) :
      Real.log (localMax x (v p)) ≤ (if arch p then (1 : ℝ) else 0) * Y := by
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_localMax hx _))).mpr
    apply ciSup_le
    intro i
    cases p with
    | inl p =>
      change p (x i) ≤ Real.exp (1 * Y)
      rw [one_mul]
      cases i with
      | none => rw [hx, map_one]; exact Real.one_le_exp_iff.mpr hy
      | some i =>
        rw [← InfinitePlace.norm_embedding_eq]
        exact ha p.embedding i
    | inr p =>
      change p (x i) ≤ Real.exp (0 * Y)
      rw [zero_mul, Real.exp_zero]
      cases i with
      | none => simp [hx]
      | some i => exact hf p i
  obtain ⟨s,_,_,hs⟩ := cover x 0 0
  change Height.logHeight x / finrank ℚ K ≤ Y
  rw [← tupleHeight hx hs]
  refine (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hlocal p) (weight_nonneg p)).trans ?_
  simp only [← mul_assoc, ← Finset.sum_mul, normalized, one_mul, le_refl]

/-- In particular integral entries need only the conjugate bounds. -/
theorem integralBasisBound (b : A → K) {Y : ℝ} (hy : 0 ≤ Y)
    (ha : ∀ σ : K →+* ℂ, ∀ i, ‖σ (b i)‖ ≤ Real.exp Y)
    (hint : ∀ i, IsIntegral ℤ (b i)) :
    Height.logHeight (fun i : Option A => i.elim 1 b) / finrank ℚ K ≤ Y := by
  apply basisBound b hy ha
  intro p i
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K p.maximalIdeal (⟨b i, hint i⟩ : 𝓞 K)

#print axioms basisBound
#print axioms integralBasisBound
end Buchi.S4.Window.NF
