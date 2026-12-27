import Mathlib

/-! The normal-closure step of TwoRadicals §4. Take one basis vector
from each embedded copy of the small field, not a power basis in the
whole normal closure. The logarithmic cost only counts embeddings. -/

open Module
open scoped Pointwise
namespace Buchi.S4
noncomputable section

variable {K E I J : Type} [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]

private theorem span_copy (b : Basis I ℚ K) (σ : K →ₐ[ℚ] E) :
    (Algebra.adjoin ℚ (Set.range σ)).toSubmodule =
    Submodule.span ℚ (Set.range fun i => σ (b i)) := by
  change (Algebra.adjoin ℚ (σ.range : Set E)).toSubmodule = _
  rw [Algebra.adjoin_eq]
  have he := congrArg (Submodule.map σ.toLinearMap) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at he
  exact he.symm

private theorem span_products (b : Basis I ℚ K) (σ : J → K →ₐ[ℚ] E) (s : Finset J) :
    (Algebra.adjoin ℚ (⋃ j ∈ s, Set.range (σ j))).toSubmodule =
    ∏ j ∈ s, Submodule.span ℚ (Set.range fun i => σ j (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Algebra.adjoin_empty, Algebra.toSubmodule_bot]
  | @insert j s hj ih =>
    have hu : (⋃ i ∈ insert j s, Set.range (σ i)) =
        Set.range (σ j) ∪ ⋃ i ∈ s, Set.range (σ i) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      aesop
    rw [Finset.prod_insert hj, hu, Algebra.adjoin_union_coe_submodule,
      span_copy b, ih]

variable [FiniteDimensional ℚ E] [Fintype J]

theorem span_copy_products (b : Basis I ℚ K) (σ : J → K →ₐ[ℚ] E)
    (hg : IntermediateField.adjoin ℚ (⋃ j, Set.range (σ j)) = ⊤) :
    Submodule.span ℚ (∏ j, Set.range fun i => σ j (b i)) = ⊤ := by
  have ha : Algebra.adjoin ℚ (⋃ j, Set.range (σ j)) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)).mp hg
  rw [← Submodule.prod_span, ← span_products b σ Finset.univ]
  simp [ha]

theorem small_basis_of_copies (b : Basis I ℚ K) (σ : J → K →ₐ[ℚ] E)
    (hg : IntermediateField.adjoin ℚ (⋃ j, Set.range (σ j)) = ⊤) {U : ℝ}
    (hb : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (b i)‖ ≤ Real.exp U)
    (hi : ∀ i, IsIntegral ℤ (b i)) :
    ∃ (A : Type) (_ : Fintype A) (c : Basis A ℚ E),
      (∀ ψ : E →+* ℂ, ∀ a, ‖ψ (c a)‖ ≤ Real.exp (Fintype.card J * U)) ∧
      (∀ a, IsIntegral ℤ (c a)) := by
  let S := ∏ j, Set.range fun i => σ j (b i)
  obtain ⟨v,hv,hspan,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  let c := Basis.mk hlin (hspan.trans (span_copy_products b σ hg)).ge
  have hc (i) : c i ∈ S := by rw [show c i = v i from Basis.mk_apply ..]; exact hv i
  refine ⟨_,inferInstance,c,?_,?_⟩
  · intro ψ a
    obtain ⟨g,hg,he⟩ := (Set.mem_fintype_prod _ _).mp (hc a)
    rw [← he, map_prod, norm_prod, Real.exp_nat_mul]
    apply le_trans _ (show (∏ _ : J, Real.exp U) = _ by simp).le
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    obtain ⟨i,hi'⟩ := hg j
    rw [← hi']
    exact hb (ψ.comp (σ j).toRingHom) i
  · intro a
    obtain ⟨g,hg,he⟩ := (Set.mem_fintype_prod _ _).mp (hc a)
    rw [← he]
    refine IsIntegral.prod _ fun j _ => ?_
    obtain ⟨i,hi'⟩ := hg j
    rw [← hi']
    exact (hi i).map (σ j)

#print axioms span_copy_products
#print axioms small_basis_of_copies
end
end Buchi.S4
