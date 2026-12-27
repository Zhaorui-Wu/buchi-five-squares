import SectionMain
import BoundaryOrders

open Module IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

def OrderGeometry : Prop :=
  ∀ (Y : Roots) (H : ℕ), RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ (E : Type) [Field E] [CharZero E] (a : Fin 5 → E), CurveRoom a Y H →
    BoundaryOrders a Y H

theorem OrderGeometry.branches (h : OrderGeometry) : BranchGeometry := by
  intro Y H hY hn hh E _ _ a c
  exact (h Y H hY hn hh E a c).actual

/-- Alternative to the image-coverage input: count branches, keeping
all multiplicities even if distinct places project to one direction. -/
theorem integer_height_of_orders (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : OrderGeometry) (sections : SectionGeometry) (poles : PoleGeometry)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_sections hp abc mit boundary.branches sections poles z hz hne

#print axioms integer_height_of_orders
end
end Buchi.S4
