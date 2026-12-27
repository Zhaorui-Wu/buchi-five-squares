import P.SmallPlaneModels.DifferentialsAndResidues.Canon2

/-! §4.2: a Project 11-internal target, not an import of the statements-only
build. Compare the negative-degree argument in finrankEqGenus_3. -/

namespace Buchi.S4
open Module AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [submoduleInProof_4 k F]

/-- For every positive divisor degree on a geometric genus-one field, ℓ(D)=deg D.
Apply to D = 2q and 3q. Descent of a small basis to E is a separate problem. -/
theorem genusOneDimension (D : Dv k F) (hg : genusImpl k F = 1)
    (hd : 0 < D.degree) : (canonicalHeights_2 D : ℤ) = D.degree := by
  obtain ⟨ω, W, hW⟩ := valuationSubringIdentity_2 (k := k) (F := F)
  have hrr := hW.canonInProof D
  have hdeg := hW.canonInProof.asIdealEqP.1
  have hneg : (W - D).degree < 0 := by
    rw [map_sub, hdeg, hg]
    omega
  have hz : canonicalHeights_2 (W - D) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 hneg, finrank_bot]
  rw [hz, hg] at hrr
  omega

end Buchi.S4

#print axioms Buchi.S4.genusOneDimension
