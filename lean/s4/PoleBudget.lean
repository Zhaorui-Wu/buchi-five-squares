import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero
open AlgebraicFunctionFields.V AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory
open Module IntermediateField
namespace Buchi.S4
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

theorem poleDegree {ξ z : F} (ht : Transcendental k ξ) (hz : Transcendental k z)
    (h : z ∈ pImpl (natDegreeBound k ξ)⁻) :
    finrank k⟮z⟯ F ≤ finrank k⟮ξ⟯ F := by
  have hn : z ≠ 0 := by intro he; exact hz (he ▸ isAlgebraic_zero)
  have hz' := (addIff_4 hn).mp h
  have hs : (natDegreeBound k z)⁻ ≤ (natDegreeBound k ξ)⁻ := by
    rw [negPart_def]
    exact sup_le (neg_le_iff_add_nonneg.mpr (by simpa [add_comm] using hz')) (negPart_nonneg _)
  have hd := degreeNonneg (sub_nonneg.mpr hs)
  rw [map_sub, degreeEqFinrank ht, degreeEqFinrank hz] at hd
  omega

/-- A nonzero degree-d expression in functions with poles bounded by A
cannot vanish at more than d deg A distinct sample places away from A.
S is the sum of those places. -/
theorem sampleInjectivity (A S : Dv k F) (d : ℕ) (z : F)
    (h : z ∈ pImpl (d • A - S)) (many : (d : ℤ) * A.degree < S.degree) : z = 0 := by
  have hneg : (d • A - S).degree < 0 := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    omega
  rw [botIdentity_4 hneg] at h
  exact h

#print axioms poleDegree
#print axioms sampleInjectivity
end Buchi.S4
