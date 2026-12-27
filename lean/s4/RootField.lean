import WindowOne
import GeometricSplit

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Module
local notation "PS" => PowerSeries AA

def rootField (E : IntermediateField ℚ AA) (r w : PS) : IntermediateField ℚ AA :=
  adjoin ℚ ((E : Set AA) ∪ (Set.range (fun n => PowerSeries.coeff n r) ∪
    Set.range (fun n => PowerSeries.coeff n w)))

theorem rootField_le {E K : IntermediateField ℚ AA} {r w : PS} :
    rootField E r w ≤ K ↔ E ≤ K ∧
      (∀ n, PowerSeries.coeff n r ∈ K) ∧ ∀ n, PowerSeries.coeff n w ∈ K := by
  rw [rootField,adjoin_le_iff,Set.union_subset_iff,Set.union_subset_iff,
    Set.range_subset_iff,Set.range_subset_iff]
  rfl

variable {e : D →ₐ[AA] LaurentSeries AA} {E : IntermediateField ℚ AA}

theorem rootField_finite [FiniteDimensional ℚ E] {m : Mark AA D}
    (hm : MarkFormula E P u v m) (he : PhysicalChart x z u v e)
    {r w : PS} (ht : TwoRoots e m r w) :
    NumberField (rootField E r w) ∧ finrank ℚ (rootField E r w) ≤ 4 * finrank ℚ E := by
  obtain ⟨K,hle,hf,hdeg,ht',hu⟩ :=
    germQuartic E r w m.a hm.1 (hm.first_coeff he ht.1) ht.2
  have hsub : rootField E r w ≤ K := rootField_le.mpr ⟨hle,ht',hu⟩
  have hfin : FiniteDimensional ℚ (rootField E r w) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hsub).toLinearMap (IntermediateField.inclusion hsub).injective
  exact ⟨⟨⟩,(finrank_le_of_le_right hsub).trans hdeg⟩

#print axioms rootField_finite
end
end Buchi.S4
