import GeometryMain
import GermBasisTower

open Module NumberField IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {r w : PS} {l : ℝ}

theorem constant_eq_first {f : PS} (h : constantCoeff f ≠ 0) :
    firstNonzero f = constantCoeff f := by
  rw [firstNonzero,coeff_divXPowOrder,not_not.mp (mt order_ne_zero_iff_constCoeff_eq_zero.mp h)]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem field_stages (hr : constantCoeff r ≠ 0) (hw : constantCoeff w ≠ 0) :
    E ⊔ ℚ⟮firstNonzero r,firstNonzero w⟯ =
      ((E⟮constantCoeff r⟯⟮constantCoeff w⟯).restrictScalars E).restrictScalars ℚ := by
  rw [constant_eq_first hr,constant_eq_first hw,adjoin_simple_adjoin_simple,
    restrictScalars_adjoin_eq_sup]

#print axioms field_stages
end
end Buchi.S4
