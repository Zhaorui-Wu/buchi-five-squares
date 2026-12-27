import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero
import MordellPlaneCurves
open AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel

namespace Buchi.S4
variable {F : Type} [Field F] [Algebra AlgebraicNumbers F]
  [submoduleInProof_4 AlgebraicNumbers F]

/-- From the internal existence proof to the exact premise used in the public theorem. -/
theorem publicGenus : Genus F (genusImpl AlgebraicNumbers F) := by
  obtain ⟨N,h⟩ := genusGenus (k := AlgebraicNumbers) (F := F)
  refine ⟨N, fun D hd => ?_⟩
  change (finrank AlgebraicNumbers
    (Submodule.span AlgebraicNumbers (↑(pImpl (k := AlgebraicNumbers) (F := F) D) : Set F)) : ℤ) +
    genusImpl AlgebraicNumbers F = _
  rw [Submodule.span_eq]
  exact h D hd

#print axioms publicGenus
end Buchi.S4
