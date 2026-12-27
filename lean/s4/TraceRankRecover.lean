import TraceRankExact

open Polynomial
open HahnSeries (ofPowerSeries)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra k F]
  {a f : F} {e d r : ℕ} {g : PowerSeries k}
local notation "τ" => ofPowerSeries ℤ k

theorem finite_regular (φ : K →+* k) (Δ : Polynomial K) (α : K) (he : 0 < e)
    (ι : F →ₐ[k] LaurentSeries k)
    (hx : ι a = τ (PowerSeries.C (φ α) + PowerSeries.X^e))
    (hf : f ≠ 0) (hΔ : aeval a (Δ.map φ) ≠ 0)
    (hg : τ g = ι (aeval a (Δ.map φ) * f))
    (hd : PowerSeries.X ^ (e * rootMultiplicity α Δ) ∣ g) : 0 ≤ (ι f).order := by
  have ht := (_root_.map_ne_zero ι).mpr hΔ
  have hu := (_root_.map_ne_zero ι).mpr hf
  have hp : Δ ≠ 0 := fun hz => hΔ (by rw [hz,Polynomial.map_zero,map_zero])
  rw [map_mul] at hg
  have hl := order_of_dvd hd (hg.trans_ne (mul_ne_zero ht hu))
  rw [hg,HahnSeries.order_mul ht hu, finite_exact φ Δ hp α he ι hx ht,
    Nat.cast_mul] at hl
  omega

theorem infinity_regular (Δ : Polynomial k) (he : 0 < e)
    (ι : F →ₐ[k] LaurentSeries k) (hx : τ (PowerSeries.X^e) * ι a = 1)
    (hf : f ≠ 0) (hΔ : aeval a Δ ≠ 0)
    (hg : τ g = τ (PowerSeries.X^e) ^ d * ι (aeval a Δ * f))
    (hd : PowerSeries.X ^ (e*(d-Δ.natDegree)-r) ∣ g) :
    -(r:ℤ) ≤ (ι f).order := by
  have ht := (_root_.map_ne_zero ι).mpr hΔ
  have hu := (_root_.map_ne_zero ι).mpr hf
  have hp : Δ ≠ 0 := fun hz => hΔ (by rw [hz,map_zero])
  have hx' := pow_ne_zero d (left_ne_zero_of_mul (hx.trans_ne one_ne_zero))
  rw [map_mul] at hg
  have hl := order_of_dvd hd (hg.trans_ne (mul_ne_zero hx' (mul_ne_zero ht hu)))
  rw [hg,HahnSeries.order_mul hx' (mul_ne_zero ht hu),HahnSeries.order_mul ht hu,
    infinity_exact Δ hp he ι hx ht,HahnSeries.order_pow,map_pow,HahnSeries.order_pow,
    HahnSeries.ofPowerSeries_X,HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (d:ℤ)] at hl
  have hh : e*d ≤ (e*(d-Δ.natDegree)-r) + r + e*Δ.natDegree := by
    have h := Nat.mul_le_mul_left e (show d ≤ (d-Δ.natDegree) + Δ.natDegree by omega)
    rw [Nat.mul_add] at h
    omega
  have hh' := Int.ofNat_le.mpr hh
  simp only [Nat.cast_add,Nat.cast_mul] at hh'
  omega

#print axioms finite_regular
#print axioms infinity_regular

end Buchi.S4.Window.NF.RR
