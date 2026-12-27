import UniformLocal
import TraceRankOrder

open AlgebraicFunctionFields.V HahnSeries
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4 Buchi.S4.Window.NF.RR

namespace Buchi.S2
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "emb" => HahnSeries.ofPowerSeries ℤ AA
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]

/-- Simultaneously clear the poles of the five coordinates at one place.
An attained pole bound makes the resulting projective germ primitive. -/
theorem branch_regular (p : valuationSubringInProof AA D) (b : Fin 5 → D) (m : ℤ)
    (hm : 0 ≤ m) (h : ∀ i, -m ≤ p.valuationIdentity (b i))
    (ht : m = 0 ∨ ∃ i, b i ≠ 0 ∧ p.valuationIdentity (b i) = -m) :
    ∃ (ι : D →ₐ[AA] LaurentSeries AA) (w : PowerSeries AA) (y : Fin 5 → PowerSeries AA),
      (∀ a ≠ 0, (ι a).order = p.valuationIdentity a) ∧
      w ≠ 0 ∧ (w.order.toNat : ℤ) = m ∧
      (∀ i, emb (y i) = emb w * ι (b i)) ∧
      (w.constantCoeff ≠ 0 ∨ ∃ i, (y i).constantCoeff ≠ 0) := by
  obtain ⟨ι,ho,_⟩ := uniformizable AA D p p.u (by rw [p.withZeroIdentity.2.1]; decide)
  let w : PowerSeries AA := PowerSeries.X ^ m.toNat
  have hw : w ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  have hr (i : Fin 5) : -(m.toNat:ℤ) ≤ (ι (b i)).order := by
    rw [hn]
    by_cases hi : b i = 0
    · rw [hi,map_zero,order_zero]; omega
    rw [ho _ hi]
    exact h i
  choose y hy using fun i => clearPole (hr i)
  refine ⟨ι,w,y,ho,hw,?_,hy,?_⟩
  · simp [w,PowerSeries.order_X_pow,hn]
  rcases ht with h0|⟨i,hi,he⟩
  · left
    simp [w,h0]
  right
  refine ⟨i,?_⟩
  have hw' : emb w ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hw
  have hi' : ι (b i) ≠ 0 := (map_ne_zero _).mpr hi
  have hy' : emb (y i) ≠ 0 := by rw [hy]; exact mul_ne_zero hw' hi'
  have hz : (emb (y i)).order = 0 := by
    rw [hy,order_mul hw' hi',ho _ hi,he,map_pow,order_pow,ofPowerSeries_X,
      order_single one_ne_zero,nsmul_eq_mul,mul_one,hn,add_neg_cancel]
  have hc := coeff_order_eq_zero.not.mpr hy'
  rw [hz,← Nat.cast_zero (R := ℤ),ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff] at hc
  exact hc

#print axioms branch_regular
end
end Buchi.S2
