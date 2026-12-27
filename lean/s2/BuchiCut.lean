import RungeMain
import CutMain
import ParamHigherSharp

/-! Entry with only the final geometry of the four-coordinate map left.
The external arithmetic statements are supplied separately by Project 11. -/

namespace Buchi.S2
open Buchi.S4 Buchi.S4.Window Buchi.S5 Buchi.S11.Source06

theorem CutGeometry.boundary (cut : CutGeometry) : PlaceGeometry :=
  cut.places runge_slopes

theorem integer_height_of_landing (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (cut : CutGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_cut hp abc mit runge_slopes cut higherSections z hz hne

#print axioms integer_height_of_landing
end Buchi.S2
