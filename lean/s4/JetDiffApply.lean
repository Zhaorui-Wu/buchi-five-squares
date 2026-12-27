import JetEquationDef
import JetDiffCalc
open Polynomial NumberField MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {K : Type} [Field K] {E : IntermediateField ℚ AA} [Algebra E K] {n : ℕ}

theorem equation_at {p : Fin n → Polynomial E} {b : Row K} (h : b.LocalEquation p) :
    atBranch b.ordinate (equation p b) = 0 := by
  have he (f : K[X]) : (↑(expand K b.e f) : PowerSeries K) =
      aeval (PowerSeries.X ^ b.e) f := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial j a => simp [← C_mul_X_pow_eq_monomial]
  simp only [equation,map_add,map_pow,atBranch_X,map_sum,map_mul,atBranch_C,he]
  exact h

#print axioms equation_at
end
end Buchi.S4.Window.NF.RR.JD
