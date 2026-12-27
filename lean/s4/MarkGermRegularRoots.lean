import MarkGermRegularEven
import GermSquare

open PowerSeries AlgebraicFunctionFields.V
namespace Buchi.S4.Mark
noncomputable section

variable {k R : Type} [Field k] [Field R] [Algebra k R]
  [IsAlgClosed k] [submoduleInProof_4 k R] [CharZero k]
  {r : R} {s : PowerSeries k} (M : Mark k R)

omit [IsAlgClosed k] [CharZero k] in
private theorem order_unit {f : PowerSeries k} (h : constantCoeff f ≠ 0) :
    order f = 0 := order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr h))

/-- No sign restriction is needed. If u specializes to a, its other
    factor u+a is a unit, and the cubic gives the even order of x-a. -/
theorem germ_shift_even (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) (u : PowerSeries k)
    (hu : HahnSeries.ofPowerSeries ℤ k (u^2) = ι M.first) :
    ∃ n : ℕ, (u-C M.a).order = ↑(2*n : ℕ) := by
  by_cases hm : constantCoeff u = M.a
  · obtain ⟨x,y,hx,hy⟩ := M.germ_xy ι hι hr hp
    have he : u^2 = C M.a * x := by
      apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
      change HahnSeries.ofPowerSeries ℤ k _ = HahnSeries.ofPowerSeries ℤ k _
      rw [hu,first,map_mul,hι,hx,map_mul,HahnSeries.ofPowerSeries_C]
    have hx₀ : constantCoeff x = M.a := by
      have h := congrArg PowerSeries.constantCoeff he
      rw [map_pow,hm,map_mul,constantCoeff_C,pow_two] at h
      exact mul_left_cancel₀ M.ha h.symm
    have hf : (u-C M.a)*(u+C M.a) = C M.a*(x-C M.a) := by
      linear_combination he
    have h₁ : order (u+C M.a) = 0 := order_unit (by
      rw [map_add,hm,constantCoeff_C,← two_mul]
      exact mul_ne_zero two_ne_zero M.ha)
    have h₂ : order (C M.a) = 0 := order_unit (by simpa using M.ha)
    have h₃ : order x = 0 := order_unit (by rw [hx₀]; exact M.ha)
    have h₄ : order (x-C M.b) = 0 := order_unit (by
      rw [map_sub,hx₀,constantCoeff_C]
      exact sub_ne_zero.mpr M.hab)
    have hs := congrArg PowerSeries.order hf
    rw [order_mul,order_mul,h₁,h₂,zero_add,add_zero] at hs
    have ho := congrArg PowerSeries.order (M.germ_cubic ι hι hx hy)
    rw [order_mul,order_mul,h₃,h₄,zero_add,add_zero,order_pow] at ho
    have hn : y ≠ 0 := by
      intro hz
      exact (map_ne_zero ι).mpr M.y_ne (hy.trans (by rw [hz,map_zero]))
    exact ⟨y.order.toNat,by rw [hs,← ho,nsmul_eq_mul,Nat.cast_mul,coe_toNat_order hn]⟩
  · refine ⟨0,?_⟩
    rw [order_unit (by rw [map_sub,constantCoeff_C]; exact sub_ne_zero.mpr hm)]
    simp

theorem sqrt_of_even (w : PowerSeries k) (n : ℕ) (hn : w.order = ↑(2*n : ℕ)) :
    ∃ u : PowerSeries k, u^2 = w := by
  have hne : w ≠ 0 := order_eq_top.not.mp (by rw [hn]; exact ENat.natCast_ne_top _)
  have hcoeff : coeff (2*n) w ≠ 0 := by
    simpa only [hn,ENat.toNat_natCast] using coeff_order hne
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (coeff (2*n) w) zero_lt_two
  have ha' : a ≠ 0 := fun h => hcoeff (by rw [← ha,h]; norm_num)
  obtain ⟨u,⟨_,hu⟩,_⟩ := germ_square_even w n a ha' hn ha.symm
  exact ⟨u,hu⟩

theorem germ_first_root (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) :
    ∃ u : PowerSeries k, HahnSeries.ofPowerSeries ℤ k (u^2) = ι M.first := by
  obtain ⟨w,n,hw,hn,_⟩ := M.germ_first_even ι hι hr hp
  obtain ⟨u,hu⟩ := sqrt_of_even w n hn
  exact ⟨u, by rw [hu,hw]⟩

theorem germ_second_root (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) (u : PowerSeries k)
    (hu : HahnSeries.ofPowerSeries ℤ k (u^2) = ι M.first) :
    ∃ w : PowerSeries k, w^2 = u - C M.a := by
  obtain ⟨n,hn⟩ := M.germ_shift_even ι hι hr hp u hu
  exact sqrt_of_even _ n hn

#print axioms germ_first_root
#print axioms germ_second_root
end
end Buchi.S4.Mark
