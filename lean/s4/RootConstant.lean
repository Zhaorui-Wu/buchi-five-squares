import RootSmall

open Module NumberField IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {r w : PS} {l : ℝ}

theorem adjoin_generator (F : Type) [Field F] [Algebra F AA] (t : AA) :
    F⟮AdjoinSimple.gen F t⟯ = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple,lift_top]
  rfl

theorem constant_nonzero [NumberField E] (x a : 𝓞 E)
    (ha : a ≠ 0) (hx : x*(x-a) ≠ 0)
    (hr : (constantCoeff r)^2 = ((↑(a*x):E):AA))
    (hw : (constantCoeff w)^2 = constantCoeff r - ((a:E):AA)) :
    constantCoeff r ≠ 0 ∧ constantCoeff w ≠ 0 := by
  have H : ∀ z : 𝓞 E, ((z:E):AA) = 0 → z = 0 :=
    fun z h => RingOfIntegers.coe_injective (E.val.injective h)
  constructor
  · intro he
    rw [he,zero_pow (by decide)] at hr
    exact mul_ne_zero ha (left_ne_zero_of_mul hx) (H _ hr.symm)
  · intro he
    rw [he,zero_pow (by decide)] at hw
    rw [sub_eq_zero.mp hw.symm] at hr
    apply mul_ne_zero ha (right_ne_zero_of_mul hx)
    apply H
    change E.val (algebraMap (𝓞 E) E (a*(x-a))) = 0
    rw [mul_sub,map_sub,map_sub,← sq,map_pow,map_pow]
    exact sub_eq_zero.mpr hr.symm

#print axioms constant_nonzero
end
end Buchi.S4
