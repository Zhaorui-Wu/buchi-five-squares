import RootConstant
import PhysicalIntegralScale

open Module NumberField IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {r w : PS} {l : ℝ}

theorem first_scale (f : PS) (d n : ℕ) (hd : 0 < d) :
    firstNonzero ((d:PS)^n * f) = (d:AA)^n * firstNonzero f := by
  have hh : constantCoeff ((d:PS)^n) ≠ 0 := by
    rw [map_pow,map_natCast]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  have h₁ := constant_eq_first hh
  rw [map_pow,map_natCast] at h₁
  rw [← h₁]
  simp only [firstNonzero,divXPowOrder_mul,coeff_zero_eq_constantCoeff_apply,map_mul]

theorem adjoin_scaled (x : AA) (d n : ℕ) (hd : 0 < d) :
    ℚ⟮(d:AA)^n * x⟯ = ℚ⟮x⟯ := by
  rw [mul_comm,← adjoin_simple_mul_algebraMap x ((d:ℚ)^n)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne'))]
  simp

theorem Wild.scale (h : Wild E r w l) (d : ℕ) (hd : 0 < d) :
    Wild E ((d:PS)^2*r) ((d:PS)*w) l := by
  unfold Wild at *
  have ha (x y : AA) : ℚ⟮x,y⟯ = ℚ⟮x⟯ ⊔ ℚ⟮y⟯ := by
    rw [← adjoin_union,Set.singleton_union]
  have hw : firstNonzero ((d:PS)*w) = (d:AA)^1 * firstNonzero w := by
    simpa only [pow_one] using first_scale w d 1 hd
  rw [first_scale _ _ _ hd,hw,ha,adjoin_scaled _ _ _ hd,adjoin_scaled _ _ _ hd,← ha]
  exact h

#print axioms Wild.scale
end
end Buchi.S4
