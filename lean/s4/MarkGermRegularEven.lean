import MarkGermRegular

open PowerSeries AlgebraicFunctionFields.V
namespace Buchi.S4.Mark
noncomputable section

variable {k R : Type} [Field k] [Field R] [Algebra k R] (M : Mark k R)

theorem germ_cubic (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    {x y : PowerSeries k}
    (hx : ι M.x = HahnSeries.ofPowerSeries ℤ k x)
    (hy : ι M.y = HahnSeries.ofPowerSeries ℤ k y) :
    y^2 = x * (x-C M.a) * (x-C M.b) := by
  apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
  change HahnSeries.ofPowerSeries ℤ k _ = HahnSeries.ofPowerSeries ℤ k _
  rw [map_pow,map_mul,map_mul,map_sub,map_sub,HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_C,← hx,← hy,← hι,← hι,← map_pow,M.cubic]
  simp only [map_mul,map_sub]

private theorem order_unit {f : PowerSeries k} (h : constantCoeff f ≠ 0) :
    order f = 0 := order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr h))

theorem germ_even (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    {x y : PowerSeries k}
    (hx : ι M.x = HahnSeries.ofPowerSeries ℤ k x)
    (hy : ι M.y = HahnSeries.ofPowerSeries ℤ k y) :
    ∃ n : ℕ, x.order = ↑(2*n : ℕ) := by
  by_cases h : constantCoeff x = 0
  · have hn : y ≠ 0 := by
      intro hz
      exact (map_ne_zero ι).mpr M.y_ne (hy.trans (by rw [hz,map_zero]))
    have ho := congrArg PowerSeries.order (M.germ_cubic ι hι hx hy)
    have ha : order (x-C M.a) = 0 := order_unit (by simp [h,M.ha])
    have hb : order (x-C M.b) = 0 := order_unit (by simp [h,M.hb])
    rw [order_mul,order_mul,ha,hb,add_zero,add_zero,order_pow] at ho
    refine ⟨y.order.toNat,?_⟩
    rw [Nat.cast_mul,coe_toNat_order hn,← ho,nsmul_eq_mul]
  · exact ⟨0,by simp [order_unit h]⟩

variable [IsAlgClosed k] [submoduleInProof_4 k R] {r : R} {s : PowerSeries k}

theorem germ_first_even (ι : R →+* LaurentSeries k)
    (hι : ∀ c : k, ι (algebraMap k R c) = HahnSeries.C c)
    (hr : ι r = HahnSeries.ofPowerSeries ℤ k s)
    (hp : M.q.valuationIdentity r < 0) :
    ∃ (w : PowerSeries k) (n : ℕ), ι M.first = HahnSeries.ofPowerSeries ℤ k w ∧
      w.order = ↑(2*n : ℕ) ∧ coeff (2*n) w ≠ 0 := by
  obtain ⟨x,y,hx,hy⟩ := M.germ_xy ι hι hr hp
  obtain ⟨n,hn⟩ := M.germ_even ι hι hx hy
  have hw : order (C M.a*x) = ↑(2*n : ℕ) := by
    rw [order_mul,order_unit (by simpa using M.ha : constantCoeff (C M.a) ≠ 0),zero_add,hn]
  refine ⟨C M.a*x,n,by rw [first,map_mul,hι,hx,map_mul,HahnSeries.ofPowerSeries_C],hw,?_⟩
  have hne := order_eq_top.not.mp (show order (C M.a*x) ≠ ⊤ by rw [hw]; exact ENat.natCast_ne_top _)
  simpa only [hw,ENat.toNat_natCast] using coeff_order hne

#print axioms germ_first_even
end
end Buchi.S4.Mark
