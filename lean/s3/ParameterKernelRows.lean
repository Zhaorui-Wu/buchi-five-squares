import Mathlib

/-! Completing a maximal independent set of equations by coordinate rows. -/
namespace Buchi.S3.Param
open Matrix Module Submodule

variable {ι κ : Type*} [Fintype κ]

private theorem kernel_orthogonal (A : Matrix ι κ ℚ) (s : Set (κ → ℚ))
    (hs : span ℚ s = span ℚ (Set.range A.row)) (x : κ → ℚ) :
    A *ᵥ x = 0 ↔ ∀ y ∈ s, y ⬝ᵥ x = 0 := by
  have ortho (t : Set (κ → ℚ)) :
      (∀ y ∈ t, y ⬝ᵥ x = 0) ↔ ∀ y ∈ span ℚ t, y ⬝ᵥ x = 0 := by
    refine ⟨fun h y hy => ?_, fun h y hy => h y (subset_span hy)⟩
    induction hy using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp
    | add z w _ _ hz hw => rw [add_dotProduct, hz, hw, zero_add]
    | smul c z _ hz => rw [smul_dotProduct, hz, smul_zero]
  rw [ortho s, hs, ← ortho]
  exact ⟨fun h _ ⟨i,hi⟩ => hi ▸ congrFun h i, fun h => funext fun i => h _ ⟨i,rfl⟩⟩

/-- The rows of D are bounded by the original height, D is invertible over ℚ,
and a specified subset of its equations defines the whole kernel. -/
theorem parameterKernel_rows [DecidableEq κ] (A : Matrix ι κ ℤ) (R : ℝ)
    (hR : 1 ≤ R) (hA : ∀ i j, |(A i j:ℝ)| ≤ R) :
    ∃ (D : Matrix κ κ ℤ) (I : Set κ),
      (∀ i j, |(D i j:ℝ)| ≤ R) ∧ IsUnit (D.map (Int.castRingHom ℚ)) ∧
      ∀ x : κ → ℚ, A.map (Int.castRingHom ℚ) *ᵥ x = 0 ↔
        ∀ i ∈ I, (D.map (Int.castRingHom ℚ) *ᵥ x) i = 0 := by
  classical
  let T := (A.map (Int.castRingHom ℚ)).row
  obtain ⟨s,hs,hspan,hli⟩ := exists_linearIndependent ℚ (Set.range T)
  let W := Pi.basisFun ℚ κ
  obtain ⟨t,ht,hst,hsub,htli⟩ := exists_linearIndepOn_id_extension
    (show LinearIndepOn ℚ id s from hli) (show s ⊆ s ∪ Set.range W from Set.subset_union_left)
  have hlin : LinearIndependent ℚ (fun v : t => v.val) := htli
  have _ : Finite t := hlin.finite
  let _ := Fintype.ofFinite t
  have hfull : span ℚ t = ⊤ := by
    apply top_unique
    rw [← W.span_eq, Submodule.span_le]
    exact fun x hx => hsub (Or.inr hx)
  have heq : Fintype.card t = Fintype.card κ := by
    have htr : Set.range (fun v : t => v.val) = t := by ext x; simp
    rw [← finrank_span_eq_card hlin, htr, hfull, finrank_top, finrank_pi]
  let e := (Fintype.equivOfCardEq heq).symm
  have lift (i : κ) : ∃ u : κ → ℤ, (∀ j, |(u j:ℝ)| ≤ R) ∧
      (fun j => (u j:ℚ)) = (e i).val := by
    rcases ht (e i).property with h | ⟨j,hj⟩
    · obtain ⟨j,hj⟩ := hs h
      exact ⟨A j, hA j, hj⟩
    · refine ⟨Pi.single j 1, ?_, ?_⟩
      · intro l
        by_cases h : l = j
        · simpa [h] using hR
        · simpa [Pi.single_eq_of_ne h] using zero_le_one.trans hR
      · rw [← hj]
        funext l
        simp [W, Pi.basisFun_apply, Pi.single_apply]
  choose U hU hE using lift
  let D : Matrix κ κ ℤ := Matrix.of U
  have he : (D.map (Int.castRingHom ℚ)).row = (fun i => (e i).val) := funext hE
  refine ⟨D, {i | (e i).val ∈ s}, hU, linearIndependent_row_iff_isUnit.mp ?_, ?_⟩
  · rw [he]
    exact hlin.comp e e.injective
  · intro x
    rw [kernel_orthogonal _ _ hspan]
    have hval (i : κ) : (D.map (Int.castRingHom ℚ) *ᵥ x) i = (e i).val ⬝ᵥ x :=
      congrArg (fun y : κ → ℚ => y ⬝ᵥ x) (hE i)
    simp only [Set.mem_ofPred_eq, hval]
    refine ⟨fun h i hi => h _ hi, ?_⟩
    intro h y hy
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hst hy⟩
    have hyi : (e i).val = y := congrArg Subtype.val hi
    rw [← hyi] at hy ⊢
    exact h i hy

#print axioms parameterKernel_rows

end Buchi.S3.Param
