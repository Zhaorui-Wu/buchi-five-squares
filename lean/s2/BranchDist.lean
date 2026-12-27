import Mathlib

open HahnSeries
namespace Buchi.S2

variable {k D : Type} [Field k] [Field D] [Algebra k D]
local notation "emb" => ofPowerSeries ℤ k

theorem branch_order (z : PowerSeries k) (hz : z ≠ 0) :
    (emb z).order = (z.order.toNat : ℤ) := by
  obtain ⟨hn,hl⟩ := PowerSeries.order_eq_nat.mp (PowerSeries.coe_toNat_order hz).symm
  have hn' : (emb z).coeff (z.order.toNat : ℤ) ≠ 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact hn
  have hz' : emb z ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hz
  refine (order_le_of_coeff_ne_zero hn').antisymm ((le_order_iff_forall hz').mpr ?_)
  intro i hi
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  · exact hl _ (by omega)

/-- The Laurent order of a quotient of nonzero branch expansions
is the difference of their orders as power series. -/
theorem branch_distance (ι : D →ₐ[k] LaurentSeries k) (w z : PowerSeries k) (a : D)
    (hw : w ≠ 0) (hz : z ≠ 0) (he : emb z = emb w * ι a) :
    (z.order.toNat : ℤ) = (w.order.toNat : ℤ) + (ι a).order ∧ a ≠ 0 := by
  have hw' : emb w ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hw
  have hz' : emb z ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hz
  have ha : a ≠ 0 := by
    intro h
    exact hz' (by rw [he,h,map_zero,mul_zero])
  refine ⟨?_,ha⟩
  rw [← branch_order z hz,← branch_order w hw,he,order_mul hw' ((map_ne_zero ι).mpr ha)]

#print axioms branch_distance
end Buchi.S2
