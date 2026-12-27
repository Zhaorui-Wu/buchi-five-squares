import CoefficientFixed
open Polynomial IntermediateField
namespace Buchi.S9

theorem curve_simple {K : Type} [Field K] (k : Type) [Field k] [Algebra k K]
    (P : ℕ) (x v : K) (f : (adjoin k ({x^P} : Set K))[X])
    (hf : aeval v f = 0) (hd : aeval v f.derivative ≠ 0)
    (hg : adjoin (adjoin k ({x} : Set K)) ({v} : Set K) = ⊤) :
    Algebra.IsSeparable (adjoin k ({x} : Set K)) K := by
  let S := adjoin k ({x^P} : Set K)
  let L := adjoin k ({x} : Set K)
  have hs : S ≤ L := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (pow_mem (mem_adjoin_simple_self k x) _))
  letI := (inclusion hs).toRingHom.toAlgebra
  haveI : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h : IsSeparable S v := separable_of_simple_root v f hf hd
  have hv : v ∈ separableClosure L K := mem_separableClosure_iff.mpr (IsSeparable.tower_top L h)
  apply (separableClosure.eq_top_iff L K).mp
  apply top_unique
  rw [← hg]
  exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hv)

#print axioms curve_simple
end Buchi.S9
