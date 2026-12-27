import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open MvPolynomial
namespace Buchi.S9

/-- A unit system admits a nonzero maximal pivot at any point. Its
    normalized values are integral and still lie in the point field. -/
theorem unit_pivot {L K ι J : Type} [Field L] [Field K] [Fintype J]
    (V : ValuationSubring K) [Algebra L K] (U : J → MvPolynomial ι L)
    (hu : Ideal.span (Set.range U) = ⊤) (y : ι → K) :
    ∃ (d : K) (b : J → V), d ≠ 0 ∧ (∃ l, b l = 1) ∧
      (∀ j, (b j : K) = aeval y (U j) / d) ∧
      d ∈ IntermediateField.adjoin L (Set.range y) ∧
      (∀ j, (b j : K) ∈ IntermediateField.adjoin L (Set.range y)) := by
  classical
  have hn : ∃ j, aeval y (U j) ≠ 0 := by
    by_contra! h
    have hk : Ideal.span (Set.range U) ≤ RingHom.ker (aeval y : MvPolynomial ι L →ₐ[L] K) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h j
    have h1 := hk ((Ideal.eq_top_iff_one _).mp hu)
    rw [RingHom.mem_ker,map_one] at h1
    exact one_ne_zero h1
  obtain ⟨i,hi⟩ := hn
  let v := fun j => V.valuation (aeval y (U j))
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ v ⟨i,Finset.mem_univ i⟩
  have h (j : J) : ∃ a : V, (a : K) * aeval y (U l) = aeval y (U j) :=
    (V.valuation_le_iff _ _).mp (hl j (Finset.mem_univ j))
  choose b hb using h
  have hd : aeval y (U l) ≠ 0 := by
    intro hz
    exact hi ((hb i).symm.trans (by rw [hz,mul_zero]))
  have he (j : J) := (eq_div_iff hd).mpr (hb j)
  refine ⟨_, b, hd, ⟨l, Subtype.ext ((he l).trans (div_self hd))⟩, he, ?_, ?_⟩
  · exact (IntermediateField.mem_adjoin_range_iff L y _).mpr ⟨U l, 1, by simp⟩
  · intro j
    exact (IntermediateField.mem_adjoin_range_iff L y _).mpr ⟨U j, U l, he j⟩

#print axioms unit_pivot
end Buchi.S9
