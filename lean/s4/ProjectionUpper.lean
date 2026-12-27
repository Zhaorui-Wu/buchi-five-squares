import ProjectionField
import ProjectionChange
import PoleBudget

open IntermediateField Module AlgebraicFunctionFields.V
open AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory
namespace Buchi.S4
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- A shear with no loss of total degree, and field degree equal to
the plane degree. Neither a genus condition nor separability is needed. -/
theorem projectionDegree [Infinite k] {x y : Ω} (hx : Transcendental k x)
    {p : MvPolynomial (Fin 2) k} (hi : Irreducible p)
    (hr : MvPolynomial.aeval ![x,y] p = 0) (hgen : k⟮x,y⟯ = ⊤) :
    ∃ c : k, Transcendental k (y - algebraMap k Ω c * x) ∧
      finrank k⟮y - algebraMap k Ω c * x⟯ Ω = p.totalDegree := by
  obtain ⟨c, hd, hu⟩ := fullShear p hi.ne_zero
  obtain ⟨hz, he⟩ := projectionRank hx (shearIrreducible hi c) hu
    (shearRoot hr c) (shearGeneration hgen c)
  exact ⟨c, hz, he.trans hd⟩

variable [IsAlgClosed k] [submoduleInProof_4 k Ω]

theorem smallProjection {x y : Ω} (hx : Transcendental k x)
    {p : MvPolynomial (Fin 2) k} (hi : Irreducible p)
    (hr : MvPolynomial.aeval ![x,y] p = 0) (hgen : k⟮x,y⟯ = ⊤)
    (hy : y ∈ pImpl (natDegreeBound k x)⁻) :
    ∃ z : Ω, Transcendental k z ∧ z ∈ pImpl (natDegreeBound k x)⁻ ∧
      finrank k⟮z⟯ Ω = p.totalDegree := by
  obtain ⟨c, hz, hd⟩ := projectionDegree hx hi hr hgen
  have hx0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have hm : x ∈ pImpl (natDegreeBound k x)⁻ := (addIff_4 hx0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (natDegreeBound k x))]
    exact posPart_nonneg _)
  refine ⟨_, hz, ?_, hd⟩
  rw [← Algebra.smul_def]
  exact Submodule.sub_mem _ hy (Submodule.smul_mem _ c hm)

#print axioms smallProjection
end Buchi.S4
