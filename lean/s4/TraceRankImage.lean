import TraceRankBase

open AlgebraicFunctionFields.V Module Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K k F I : Type} [Field K] [Field k] [Field F] [Algebra k F] {m n r : ℕ}

def vectorOf (m : ℕ) (N : Fin n → Polynomial k) (c : Fin n × Fin (m+1)) : k :=
  (N c.1).coeff c.2.val

def sectionMap (k : Type) [Field k] [Algebra k F] (n m : ℕ) (a y δ : F) :
    (Fin n × Fin (m+1) → k) →ₗ[k] F :=
  ∑ c : Fin n × Fin (m+1), (LinearMap.proj c).smulRight (a^c.2.val * y^c.1.val / δ)

theorem sectionMap_apply (N : Fin n → Polynomial k) (a y δ : F)
    (hN : ∀ j, (N j).natDegree ≤ m) :
    sectionMap k n m a y δ (vectorOf m N) = (∑ j, aeval a (N j) * y^j.val) / δ := by
  rw [sectionMap,LinearMap.sum_apply,Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hN j)),
    ← Fin.sum_univ_eq_sum_range,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smulRight_apply,LinearMap.proj_apply,vectorOf,Algebra.smul_def,
    mul_div_assoc,mul_assoc]

variable [IsAlgClosed k] [submoduleInProof_4 k F] [Fintype I]

/-- Surjectivity onto L(rq) over the geometric field is enough for the
rank estimate over the field of definition of the equations. -/
theorem solutions_lower (A : Matrix I (Fin n × Fin (m+1)) K) (φ : K →+* k)
    (a y δ : F) (hδ : δ ≠ 0) (q : valuationSubringInProof k F)
    (hg : genusImpl k F = 1) (hr : 0 < r)
    (hrep : ∀ f ∈ pImpl (Finsupp.single q (r:ℤ)), ∃ N : Fin n → Polynomial k,
      (∀ i, (N i).natDegree ≤ m) ∧ δ*f = ∑ i, aeval a (N i) * y^i.val ∧
      (A.map φ).mulVec (vectorOf m N) = 0) : r ≤ finrank K (solutions A) := by
  let V := solutions (A.map φ)
  let L := (sectionMap k n m a y δ).comp V.subtype
  let D := Finsupp.single q (r:ℤ)
  have hin : pImpl D ≤ LinearMap.range L := by
    intro f hf
    obtain ⟨N,hN,he,hk⟩ := hrep f hf
    refine ⟨⟨vectorOf m N,hk⟩,?_⟩
    change sectionMap k n m a y δ (vectorOf m N) = f
    rw [sectionMap_apply _ _ _ _ hN,← he,mul_div_cancel_left₀ _ hδ]
  have hd : D.degree = (r:ℤ) := Finsupp.degree_single _ _
  have hrr := genusOneDimension D hg (by omega)
  have hl : canonicalHeights_2 D ≤ finrank K (solutions A) :=
    (Submodule.finrank_mono hin).trans
      ((LinearMap.finrank_range_le L).trans (solutions_baseChange A φ))
  omega

#print axioms solutions_lower
end Buchi.S4.Window.NF.RR
