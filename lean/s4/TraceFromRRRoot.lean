import TraceFromRRRootLocal
import TraceFromRRGram

open NumberField Polynomial MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] [NumberField K] {Y : ℝ}

theorem rootHeight {F : Type} [Field F] [Algebra F K] {f : Polynomial F}
    {z : K} {u : Place K → ℝ} (hu : Effective u Y) (hf : f ≠ 0)
    (hz : Polynomial.aeval z f = 0) (hc : ∀ p i, v p (algebraMap F K (f.coeff i)) ≤ u p) :
    absoluteLogHeight z ≤ Y + ((f.natDegree:ℝ)+1) := by
  let a := algebraMap F K f.leadingCoeff
  have ha : a ≠ 0 := (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hf)
  obtain ⟨s,hs,ht,_⟩ := cover (fun _ : Unit => z) z a
  rw [← height _ hs,← add_zero (∑ p ∈ packet s, weight p * Real.log (max 1 (v p z))),
    ← formula a ha ht,← Finset.sum_add_distrib,add_comm Y]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (((effectiveConv _).mul hu).mass s)
  rw [← mul_add,← Real.log_mul (zero_lt_one.trans_le (le_max_left _ _)).ne'
    ((v p).pos ha).ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos
    (zero_lt_one.trans_le (le_max_left _ _)) ((v p).pos ha))
    (rootLocal p (hu.one p) hf hz (hc p))) (weight_nonneg p)

def archOnly (K : Type) [Field K] [NumberField K] (Y : ℝ) (p : Place K) : ℝ :=
  if arch p then Real.exp Y else 1

theorem effectiveArch (hy : 0 ≤ Y) : Effective (archOnly K Y) Y where
  one p := by unfold archOnly; split <;> first | exact Real.one_le_exp_iff.mpr hy | exact le_rfl
  mass s := by
    have he (p : Place K) : Real.log (archOnly K Y p) = (if arch p then (1:ℝ) else 0)*Y := by
      unfold archOnly
      split <;> simp
    simp only [he,← mul_assoc,← Finset.sum_mul,normalized,one_mul,le_refl]

variable {E : IntermediateField ℚ AA} [Algebra E K]

private theorem houseArch (x : E) (hx : House (x:AA) 1 Y) (σ : E →+* ℂ) :
    ‖σ x‖ ≤ Real.exp Y := by
  let : Algebra E ℂ := σ.toAlgebra
  have : Algebra.IsAlgebraic E AA := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : AA →ₐ[E] ℂ := IsAlgClosed.lift
  have he : τ (x:AA) = σ x := τ.commutes x
  rw [← he]
  exact hx.arch τ.toRingHom

theorem houseLocal (x : E) (hx : House (x:AA) 1 Y) (p : Place K) :
    v p (algebraMap E K x) ≤ archOnly K Y p := by
  cases p with
  | inl p =>
    change p (algebraMap E K x) ≤ Real.exp Y
    rw [← InfinitePlace.norm_embedding_eq]
    exact houseArch x hx (p.embedding.comp (algebraMap E K))
  | inr p =>
    have hi : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := AA)).mp
      simpa using hx.integral
    have hj : IsIntegral ℤ (algebraMap E K x) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := K)).mpr hi
    change p (algebraMap E K x) ≤ 1
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K p.maximalIdeal (⟨_,hj⟩ : 𝓞 K)

theorem controlledRoot {d : ℕ} {f : Polynomial E} {z : K} (hc : Controlled f 1 d Y)
    (hf : f ≠ 0) (hz : Polynomial.aeval z f = 0) :
    absoluteLogHeight z ≤ Y + ((d:ℝ)+1) := by
  have he (i) : House (f.coeff i : AA) 1 Y := by
    have h := hc.2 i
    rw [coeff_map] at h
    exact h
  exact (rootHeight (effectiveArch (he 0).nonneg) hf hz (fun p i =>
    houseLocal _ (he i) p)).trans (by gcongr; exact hc.1)

/-- All finite branch origins are small in any number field in which
the discriminant splits. The field degree is absent from the estimate. -/
theorem discriminantHeight {n : ℕ} {l : ℝ} {A : ℤ} (q : Fin n → Polynomial ℤ)
    (hn : n ≤ B) (hl : 1 ≤ l) (hq : ∀ i, (q i).natDegree ≤ n-i.val)
    (hA : |(A:ℝ)| ≤ Real.exp l) (hc : ∀ i t, |((q i).coeff t:ℝ)| ≤ Real.exp l)
    (hd : (planeGram (scaledOver E A q)).det ≠ 0)
    {z : K} (hz : Polynomial.aeval z (planeGram (scaledOver E A q)).det = 0) :
    absoluteLogHeight z ≤ (B:ℝ)^5*l := by
  have hdeg (i) : (scaledOver E A q i).natDegree ≤ n-i.val := by
    rw [← natDegree_map_eq_of_injective E.val.toRingHom.injective,scaledOver_map]
    exact scaledDegrees q hq i
  have h := gramControl _ hn hl hdeg (scaledControl E q hn hl hq hA hc)
  apply (controlledRoot h hd hz).trans
  push_cast
  exact gramCost_le hl

#print axioms discriminantHeight
end Buchi.S4.Window.NF.RR
