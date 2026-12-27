import ProjectionUpper
import ProjectionLower

open IntermediateField Module AlgebraicFunctionFields.V MvPolynomial
namespace Buchi.S4
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  [submoduleInProof_4 k Ω]

/-- The plane degree is exactly the projection degree when both coordinates
generate the field and the second has no larger polar divisor. -/
theorem planeDegreeEq {x y : Ω} (hx : Transcendental k x)
    {p : MvPolynomial (Fin 2) k} (hi : Irreducible p)
    (hr : aeval ![x,y] p = 0) (hgen : k⟮x,y⟯ = ⊤)
    (hy : y ∈ pImpl (natDegreeBound k x)⁻) :
    p.totalDegree = finrank k⟮x⟯ Ω := by
  obtain ⟨z, hz, hm, hd⟩ := smallProjection hx hi hr hgen hy
  exact le_antisymm (hd.ge.trans (poleDegree hx hz hm))
    (relationDegreeLower hx hi.ne_zero hr hgen)

/-- Integer model, retaining the degree used before extending coefficients. -/
theorem integralPlaneDegree [CharZero k] {x y : Ω} (hx : Transcendental k x)
    {G : MvPolynomial (Fin 2) ℤ}
    (hi : Irreducible (map (algebraMap ℤ k) G))
    (hr : aeval ![x,y] (map (algebraMap ℤ k) G) = 0)
    (hgen : k⟮x,y⟯ = ⊤) (hy : y ∈ pImpl (natDegreeBound k x)⁻) :
    G.totalDegree = finrank k⟮x⟯ Ω := by
  have h := planeDegreeEq hx hi hr hgen hy
  have hf : Function.Injective (algebraMap ℤ k) := by
    intro a b hab
    simpa using hab
  rw [← h]
  unfold totalDegree
  rw [support_map_of_injective _ hf]

#print axioms integralPlaneDegree
end Buchi.S4
