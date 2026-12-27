import PlaceLift
open NumberField Module IntermediateField
noncomputable section
namespace Buchi.S4.Window.NF

variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [IsAlgClosed E]

/-- An absolute value on E for each embedding of a simple extension.
The log sum over embeddings is the log of the norm on the base field. -/
theorem conjugate (d : E) (hd : d ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (N : K), N ≠ 0 ∧
      ∃ V : Place K → I → AbsoluteValue E ℝ,
        (∀ p i x, V p i (algebraMap K E x) = v p x) ∧
        (∀ p i, arch p = false → IsNonarchimedean (V p i)) ∧
        (∀ p, ∑ i, Real.log (V p i d) = Real.log (v p N)) := by
  classical
  let L := K⟮d⟯
  let D : L := AdjoinSimple.gen K d
  have hD : D ≠ 0 := fun h => hd (congrArg Subtype.val h)
  have : FiniteDimensional K L := adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := K) d).isIntegral
  have : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  let I := L →ₐ[K] E
  choose U hu hna using liftPlace E (K := K)
  let V (p : Place K) (σ : I) := (U p).comp (σ.liftNormal E).toRingHom.injective
  refine ⟨I, inferInstance, ⟨L.val⟩, Algebra.norm K D, Algebra.norm_ne_zero_iff.mpr hD,
    V, ?_, ?_, ?_⟩
  · intro p σ x
    change U p (σ.liftNormal E (algebraMap K E x)) = _
    rw [AlgHom.commutes, hu]
  · intro p σ hp x y
    change U p (σ.liftNormal E (x+y)) ≤ max (U p (σ.liftNormal E x)) (U p (σ.liftNormal E y))
    rw [map_add]
    exact hna p hp _ _
  · intro p
    rw [← hu, Algebra.norm_eq_prod_embeddings K E D, map_prod,
      Real.log_prod (fun σ _ => (map_ne_zero _).mpr ((map_ne_zero _).mpr hD))]
    apply Finset.sum_congr rfl
    intro σ _
    change Real.log (U p (σ.liftNormal E (algebraMap L E D))) = _
    rw [AlgHom.liftNormal_commutes]
    rfl

#print axioms conjugate
end Buchi.S4.Window.NF
