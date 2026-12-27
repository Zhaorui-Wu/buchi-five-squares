import Mathlib

/-! Coefficient conjugation on the Laurent expansion at a rational point. -/
namespace Buchi.S3
noncomputable section
variable {k : Type} [Field k] [CharZero k]

/-- A coefficient automorphism leaves the local variable unchanged. -/
def conjugate (σ : k ≃ₐ[ℚ] k) : LaurentSeries k ≃+* LaurentSeries k where
  toFun r := r.map σ
  invFun r := r.map σ.symm
  left_inv r := by ext; simp
  right_inv r := by ext; simp
  map_add' _ _ := HahnSeries.map_add (σ : k →+ k)
  map_mul' _ _ := HahnSeries.map_mul (σ : k →ₙ+* k)

variable (σ : k ≃ₐ[ℚ] k)

theorem conjugate_coeff (r : LaurentSeries k) (i : ℤ) :
    (conjugate σ r).coeff i = σ (r.coeff i) := rfl

theorem conjugate_symm : (conjugate σ).symm = conjugate σ.symm := rfl

theorem conjugate_order (r : LaurentSeries k) : (conjugate σ r).order = r.order := by
  by_cases hr : r = 0
  · simp [hr]
  have hr' := (map_ne_zero (conjugate σ)).mpr hr
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [conjugate_coeff, ne_eq, map_eq_zero, HahnSeries.coeff_order_eq_zero]
    exact hr
  · apply HahnSeries.order_le_of_coeff_ne_zero
    have h := HahnSeries.coeff_order_eq_zero.not.mpr hr'
    rwa [conjugate_coeff, map_eq_zero] at h

theorem conjugate_const (c : k) :
    conjugate σ (algebraMap k (LaurentSeries k) c) =
      algebraMap k (LaurentSeries k) (σ c) := by
  rw [LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply]
  exact HahnSeries.map_C (Γ := ℤ) c (σ : k →+* k)

/-- A rational power-series germ is fixed coefficientwise. -/
theorem conjugate_germ (s : PowerSeries ℚ) :
    conjugate σ (HahnSeries.ofPowerSeries ℤ k (PowerSeries.map (algebraMap ℚ k) s)) =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.map (algebraMap ℚ k) s) := by
  let f := PowerSeries.map (algebraMap ℚ k) s
  change conjugate σ (f : LaurentSeries k) = (f : LaurentSeries k)
  ext i
  rw [conjugate_coeff, PowerSeries.coeff_coe]
  split
  · exact map_zero σ
  · rw [show f = PowerSeries.map (algebraMap ℚ k) s from rfl, PowerSeries.coeff_map]
    exact σ.commutes _

#print axioms conjugate_coeff
#print axioms conjugate_order
#print axioms conjugate_const
#print axioms conjugate_germ
end
end Buchi.S3
