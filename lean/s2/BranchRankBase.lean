import BranchCurve

/-! Extending the constants from the rationals to the algebraic numbers
does not increase the degree of the chosen coordinate projection. -/
open MordellPlaneCurves.Arithmetic.PlaneModel IntermediateField Module
namespace Buchi.S2
local notation "AA" => AlgebraicNumbers

private theorem rank_after_extension {K L D : Type} [Field K] [CharZero K] [Field L]
    [Field D] [Algebra K L] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    {S : Set D} {n : ℕ} (hg : adjoin L S = ⊤) (hf : FiniteDimensional K (adjoin K S))
    (hd : finrank K (adjoin K S) ≤ n) :
    FiniteDimensional L D ∧ finrank L D ≤ n := by
  let A := adjoin K S
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K A
  have ha : K⟮(x:D)⟯ = A := by
    rw [← lift_adjoin_simple K A x, hx, lift_top]
  have ht : L⟮(x:D)⟯ = ⊤ := by
    have h : K⟮(x:D)⟯ ≤ (L⟮(x:D)⟯).restrictScalars K :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L _)
    rw [ha] at h
    exact top_le_iff.mp (hg ▸ (show adjoin L S ≤ L⟮(x:D)⟯ from
      adjoin_le_iff.mpr fun _ hs => h (subset_adjoin K S hs)))
  have hi : IsIntegral K (x:D) := (IsIntegral.of_finite K x).map A.val
  have hi' : IsIntegral L (x:D) := hi.tower_top
  have hfin := adjoin.finiteDimensional hi'
  rw [ht] at hfin
  refine ⟨topEquiv.toLinearEquiv.finiteDimensional,?_⟩
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower K L (x:D))
    ((minpoly.monic hi).map _).ne_zero
  rw [Polynomial.natDegree_map, ← adjoin.finrank hi, ← adjoin.finrank hi',
    ha, ht, finrank_top'] at hle
  exact hle.trans hd

theorem branch_rank_base {D : Type} [Field D] [CharZero D] [Algebra AA D] {b : Fin 5 → D}
    (hg : adjoin AA (Set.range b) = ⊤) (i : Fin 5) {n : ℕ}
    (hf : FiniteDimensional ℚ⟮b i⟯ (adjoin ℚ⟮b i⟯ (Set.range b)))
    (hd : finrank ℚ⟮b i⟯ (adjoin ℚ⟮b i⟯ (Set.range b)) ≤ n) :
    FiniteDimensional AA⟮b i⟯ D ∧ finrank AA⟮b i⟯ D ≤ n := by
  let K := ℚ⟮b i⟯
  let L := AA⟮b i⟯
  have h : K ≤ L.restrictScalars ℚ :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self AA _)
  let : Algebra K L := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact rank_after_extension (K := K) (L := L) (adjoin_eq_top_of_adjoin_eq_top AA hg) hf hd

#print axioms branch_rank_base
end Buchi.S2
