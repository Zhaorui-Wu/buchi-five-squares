import GenericRoots
import RootSeparation

open Polynomial Buchi.S9
namespace Buchi.S10
variable {k L : Type} [Field k] [Field L] [IsAlgClosed L] [DecidableEq L]

/-- The plane equation over the generic coefficient field, with the
outer variable still free. -/
noncomputable def genericPoly (ρ : Slots k 21 →+* L) (F : k[X][X]) : L[X] :=
  (F.map MvPolynomial.C).map ρ

omit [IsAlgClosed L] in
theorem root_member (ρ : Slots k 21 →+* L) (F : k[X][X]) (y : L)
    (hy : y ∈ (genericPoly ρ F).roots.toFinset) :
    eval₂RingHom ρ y (F.map MvPolynomial.C) = 0 := by
  rw [coe_eval₂RingHom, eval₂_eq_eval_map]
  exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)

/-- Count distinct generic roots. The kernel description at each root
excludes derivative vanishing, so passing to a finset loses no multiplicity. -/
theorem genericPoly_roots (p : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : Slots k 21 →+* L) (hρ : Function.Injective ρ) (F : k[X][X])
    (hF : Prime F) (hd : 0 < F.natDegree) (hp : F.natDegree < p) :
    (genericPoly ρ F).roots.toFinset.card = F.natDegree := by
  have hdeg : (genericPoly ρ F).natDegree = F.natDegree := by
    rw [genericPoly, natDegree_map_eq_of_injective hρ,
      natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
  have hne : genericPoly ρ F ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact hd.ne hdeg
  have hn : (genericPoly ρ F).roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro y
    rw [count_roots]
    by_contra! h
    obtain ⟨hy,hy'⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp h
    have he := root_member ρ F y (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hy))
    apply root_simple p ρ F hd hp y (generic_kernel ρ hρ F hF hd y he)
    rw [coe_eval₂RingHom, eval₂_eq_eval_map, ← derivative_map]
    exact hy'
  rw [Multiset.toFinset_card_of_nodup hn, IsAlgClosed.card_roots_eq_natDegree, hdeg]

#print axioms root_member
#print axioms genericPoly_roots
end Buchi.S10
