import PhysicalIntegral

open MordellPlaneCurves.Arithmetic.PlaneModel AlgebraicFunctionFields.V
open Buchi.S4.Window Buchi.S4.Window.NF
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

namespace Mark
variable {k D : Type} [Field k] [CharZero k] [Field D] [Algebra k D]
    (M : Mark k D) (d : ℕ) (hd : 0 < d)

include hd in
private theorem scale_order (P : valuationSubringInProof k D) :
    P.valuationIdentity ((d:D)^2 * M.x) = P.valuationIdentity M.x := by
  have h : (d:k)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  have he : algebraMap k D ((d:k)^2) = (d:D)^2 := by simp
  rw [← he,P.orderIdentity_2 ((map_ne_zero _).mpr h) M.x_ne,P.algebraMapEqZero,zero_add]

/-- Change the split integral model by a weighted dilation. -/
def scale (M : Mark k D) (d : ℕ) (hd : 0 < d) : Mark k D where
  q := M.q
  x := (d:D)^2 * M.x
  y := (d:D)^3 * M.y
  a := (d:k)^2 * M.a
  b := (d:k)^2 * M.b
  ha := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) M.ha
  hb := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) M.hb
  hab := fun h => M.hab (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) h)
  cubic := by
    simp only [mul_pow,M.cubic,map_mul,map_pow,map_natCast]
    ring
  pole := (M.scale_order d hd M.q).trans M.pole
  regular P hP := (M.scale_order d hd P).symm ▸ M.regular P hP

theorem scale_first : (M.scale d hd).first = (d:D)^4 * M.first := by
  simp only [first,scale,map_mul,map_pow,map_natCast]
  ring

end Mark

open PowerSeries
variable {D : Type} [Field D] [Algebra AA D] {x z : ℤ} {u v : D}
    {e : D →ₐ[AA] LaurentSeries AA} {M : Mark AA D} {r w : PowerSeries AA}

theorem TwoRoots.scale (hr : TwoRoots e M r w) (d : ℕ) (hd : 0 < d) :
    TwoRoots e (M.scale d hd) ((d:PowerSeries AA)^2*r) ((d:PowerSeries AA)*w) := by
  constructor
  · rw [mul_pow,map_mul,map_pow,map_pow,map_natCast,hr.1,M.scale_first,map_mul,map_pow,
      map_natCast,← pow_mul]
  · change ((d:PowerSeries AA)*w)^2 = _ - C ((d:AA)^2*M.a)
    rw [mul_pow,hr.2,map_mul,map_pow,map_natCast,mul_sub]

theorem scaled_constant (M : Mark AA D) (d : ℕ) (hd : 0 < d) (r : PowerSeries AA) :
    (constantCoeff ((d:PowerSeries AA)^2*r))^2 / (M.scale d hd).a =
    (d:AA)^2 * ((constantCoeff r)^2 / M.a) := by
  rw [map_mul,map_pow,map_natCast]
  change _ / ((d:AA)^2 * M.a) = _
  have h : (d:AA) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [M.ha]

#print axioms TwoRoots.scale

/-- One integral model works over every physical specialization. -/
theorem Window.NF.MarkedNorm.physical_scale {l : ℝ}
    (hm : MarkedNorm v M l) (hl : 1 ≤ l) (ha : IsIntegral ℤ M.a) (hb : IsIntegral ℤ M.b) :
    ∃ (d : ℕ) (hd : 0 < d), (d:ℝ) ≤ Real.exp (3*((B:ℝ)^72*l)) ∧
      IsIntegral ℤ (M.scale d hd).a ∧ IsIntegral ℤ (M.scale d hd).b ∧
      ∀ {x z : ℤ} {u : D} {e : D →ₐ[AA] LaurentSeries AA} {r w : PowerSeries AA},
        PhysicalChart x z u v e → TwoRoots e M r w →
        TwoRoots e (M.scale d hd) ((d:PowerSeries AA)^2*r) ((d:PowerSeries AA)*w) ∧
        IsIntegral ℤ ((constantCoeff ((d:PowerSeries AA)^2*r))^2 / (M.scale d hd).a) := by
  obtain ⟨d,hd,hd',hi⟩ := hm.physical_denominator hl
  have h : IsIntegral ℤ (d:AA) := isIntegral_natCast d
  refine ⟨d,hd,hd',(h.pow 2).mul ha,(h.pow 2).mul hb,?_⟩
  intro x z u e r w he hr
  refine ⟨hr.scale d hd,?_⟩
  rw [scaled_constant,pow_two,mul_assoc]
  exact h.mul (hi he hr)

#print axioms Window.NF.MarkedNorm.physical_scale
end
end Buchi.S4
