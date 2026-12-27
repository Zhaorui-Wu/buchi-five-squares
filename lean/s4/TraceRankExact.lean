import TraceRankDvd

open Polynomial
open HahnSeries (ofPowerSeries ofPowerSeries_injective)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra k F]
  {a f : F} {e d r : ℕ} {g : PowerSeries k}
local notation "τ" => ofPowerSeries ℤ k

theorem order_of_dvd (h : PowerSeries.X^r ∣ g) (hg : τ g ≠ 0) :
    (r:ℤ) ≤ (τ g).order := by
  obtain ⟨u,rfl⟩ := h
  rw [map_mul] at hg ⊢
  rw [HahnSeries.order_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg),
    map_pow,HahnSeries.order_pow,HahnSeries.ofPowerSeries_X,HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul,mul_one]
  exact le_add_of_nonneg_right (order_nonneg_series _)

theorem unit_order (h : PowerSeries.constantCoeff g ≠ 0) : (τ g).order = 0 := by
  apply le_antisymm _ (order_nonneg_series _)
  apply HahnSeries.order_le_of_coeff_ne_zero
  rw [← Nat.cast_zero (R := ℤ),HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact h

theorem unit_eval (φ : K →+* k) (p : Polynomial K) (α : K) (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s = φ α) (hp : p.eval α ≠ 0) :
    (τ (eval₂ PowerSeries.C s (p.map φ))).order = 0 := by
  apply unit_order
  rw [hom_eval₂,hs,show PowerSeries.constantCoeff.comp (PowerSeries.C (R := k)) =
    RingHom.id k by ext z; simp,eval₂_id,eval_map,eval₂_hom]
  exact (_root_.map_ne_zero φ).mpr hp

theorem finite_exact (φ : K →+* k) (Δ : Polynomial K) (hΔ : Δ ≠ 0) (α : K)
    (he : 0 < e) (ι : F →ₐ[k] LaurentSeries k)
    (hx : ι a = τ (PowerSeries.C (φ α) + PowerSeries.X^e))
    (h : ι (aeval a (Δ.map φ)) ≠ 0) :
    (ι (aeval a (Δ.map φ))).order = (e:ℤ) * rootMultiplicity α Δ := by
  let s : PowerSeries k := PowerSeries.C (φ α) + PowerSeries.X^e
  let ψ := eval₂RingHom PowerSeries.C s
  have hs : PowerSeries.constantCoeff s = φ α := by simp [s,he.ne']
  obtain ⟨p,hp,hnd⟩ := Δ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hΔ α
  have hu := unit_eval φ p α s hs fun hz => hnd (dvd_iff_isRoot.mpr hz)
  have ht : ι (aeval a (Δ.map φ)) =
      τ (PowerSeries.X^e) ^ rootMultiplicity α Δ * τ (ψ (p.map φ)) := by
    rw [germ_eval_series ι _ hx]
    change τ (ψ (Δ.map φ)) = _
    have hψ : ψ ((X-Polynomial.C α).map φ) = PowerSeries.X^e := by simp [ψ,s]
    conv_lhs => rw [hp,Polynomial.map_mul,Polynomial.map_pow,map_mul,map_pow,hψ,map_mul,map_pow]
  rw [ht] at h ⊢
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    show (τ (ψ (p.map φ))).order = 0 from hu,add_zero,HahnSeries.order_pow,map_pow,
    HahnSeries.order_pow,HahnSeries.ofPowerSeries_X,HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm]

#print axioms finite_exact

theorem infinity_exact (Δ : Polynomial k) (hΔ : Δ ≠ 0) (he : 0 < e)
    (ι : F →ₐ[k] LaurentSeries k) (hx : τ (PowerSeries.X^e) * ι a = 1)
    (h : ι (aeval a Δ) ≠ 0) :
    (ι (aeval a Δ)).order = -((e:ℤ) * Δ.natDegree) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hi : ι a⁻¹ = τ (PowerSeries.X^e) := by
    rw [map_inv₀,← eq_inv_of_mul_eq_one_left hx]
  have hu := unit_eval (RingHom.id k) (reverse Δ) 0 (PowerSeries.X^e)
    (by simp [he.ne']) (by rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]; exact
      leadingCoeff_ne_zero.mpr hΔ)
  rw [Polynomial.map_id] at hu
  have hv : τ (eval₂ PowerSeries.C (PowerSeries.X^e) (reverse Δ)) =
      τ (PowerSeries.X^e)^Δ.natDegree * ι (aeval a Δ) := by
    rw [← germ_eval_series ι _ hi,reverse,reverse_eval ha Δ le_rfl,map_mul,map_pow,hi]
  have hx' := left_ne_zero_of_mul (hx.trans_ne one_ne_zero)
  rw [hv,HahnSeries.order_mul (pow_ne_zero _ hx') h,HahnSeries.order_pow,map_pow,
    HahnSeries.order_pow,HahnSeries.ofPowerSeries_X,HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at hu
  exact eq_neg_of_add_eq_zero_right hu

#print axioms infinity_exact
end Buchi.S4.Window.NF.RR
