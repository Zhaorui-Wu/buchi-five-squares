import PlaceNumberField
open NumberField Module MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF

variable {K : Type} [Field K] (E : Type) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]

/-- Extend the embedding into an algebraic closure of the completion.
The spectral norm agrees with the original absolute value on the base. -/
theorem liftFiniteInto {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (e : K →+* C) :
    ∃ V : AbsoluteValue E ℝ, (∀ x : K, V (algebraMap K E x) = ‖e x‖) ∧ IsNonarchimedean V := by
  let L := AlgebraicClosure C
  let : NormedField L := spectralNorm.normedField C L
  let : Algebra K L := ((algebraMap C L).comp e).toAlgebra
  let φ : E →ₐ[K] L := IsAlgClosed.lift
  refine ⟨(NormedField.toAbsoluteValue L).comp φ.toRingHom.injective, ?_, ?_⟩
  · intro x
    change spectralNorm C L (φ (algebraMap K E x)) = _
    rw [φ.commutes]
    exact spectralNorm_extends (L := L) (e x)
  · intro x y
    change spectralNorm C L (φ (x + y)) ≤ max (spectralNorm C L (φ x)) (spectralNorm C L (φ y))
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _

variable [NumberField K]

theorem liftPlace (p : Place K) :
    ∃ V : AbsoluteValue E ℝ, (∀ x : K, V (algebraMap K E x) = v p x) ∧
      (arch p = false → IsNonarchimedean V) := by
  cases p with
  | inl p =>
    let : Algebra K ℂ := p.embedding.toAlgebra
    let φ : E →ₐ[K] ℂ := IsAlgClosed.lift
    refine ⟨(NormedField.toAbsoluteValue ℂ).comp φ.toRingHom.injective, ?_, fun h => by cases h⟩
    intro x
    change ‖φ (algebraMap K E x)‖ = _
    rw [φ.commutes]
    exact p.norm_embedding_eq x
  | inr p =>
    let : NontriviallyNormedField (p.maximalIdeal.adicCompletion K) :=
      Valued.toNontriviallyNormedField _ _
    obtain ⟨V,hV,hu⟩ := liftFiniteInto E (FinitePlace.embedding p.maximalIdeal (K := K))
    exact ⟨V, fun x => (hV x).trans (p.norm_embedding_eq x), fun _ => hu⟩

#print axioms liftPlace
end Buchi.S4.Window.NF
