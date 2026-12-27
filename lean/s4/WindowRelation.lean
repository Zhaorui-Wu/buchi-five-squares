import SamplingIdeal

open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Buchi.S4

/-- A transcendental projection in a geometric function field admits
an irreducible plane equation with any second coordinate. -/
theorem geometricRelation {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    [submoduleInProof_4 k Ω] {x y : Ω} (hx : Transcendental k x) :
    ∃ p : MvPolynomial (Fin 2) k, Irreducible p ∧ aeval ![x,y] p = 0 := by
  have := finiteDimensionalInProof hx
  have hy : IsAlgebraic (Algebra.adjoin k {x}) y :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {x}) k⟮x⟯ Ω).mpr
      (IsAlgebraic.of_finite k⟮x⟯ y)
  have hd : ¬ AlgebraicIndependent k ![x,y] := by
    intro hi
    have ht := hi.transcendental_adjoin (i := 1) (s := {0}) (by simp)
    rw [Set.image_singleton] at ht
    exact ht hy
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨p, hp, hn⟩ := hd
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit a ha => exact ((ha.map (aeval ![x,y])).ne_zero hp).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hp
    rcases hp with h | h
    · exact ⟨i, hi, h⟩
    · exact ih h ha

#print axioms geometricRelation
end Buchi.S4
