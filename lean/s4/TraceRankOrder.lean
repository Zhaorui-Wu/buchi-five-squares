import TraceRankRows

open AlgebraicFunctionFields.V Polynomial HahnSeries
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k F : Type} [Field k] [Field F] [Algebra k F] {a y f : F} {m n r : ℕ}

local notation "τ" => ofPowerSeries ℤ k

theorem order_nonneg_series (g : PowerSeries k) : 0 ≤ (τ g).order := by
  by_contra! h
  have hz : τ g = 0 := coeff_order_eq_zero.mp (by
    rw [PowerSeries.coeff_coe,ite_eq_left h])
  rw [hz,order_zero] at h
  exact lt_irrefl _ h

theorem powerSeries_of_order {z : LaurentSeries k} (h : 0 ≤ z.order) :
    ∃ g : PowerSeries k, τ g = z :=
  ⟨_,LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)⟩

theorem clearPole {z : LaurentSeries k} (h : -(r:ℤ) ≤ z.order) :
    ∃ g : PowerSeries k, τ g = τ (PowerSeries.X^r) * z := by
  by_cases hz : z = 0
  · exact ⟨0,by simp [hz]⟩
  apply powerSeries_of_order
  have hx : τ (PowerSeries.X^r) ≠ 0 :=
    (map_ne_zero_iff _ ofPowerSeries_injective).mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  rw [order_mul hx hz,map_pow,order_pow,ofPowerSeries_X,order_single one_ne_zero,
    nsmul_eq_mul,mul_one]
  omega

theorem germ_apply (ι : F →ₐ[k] LaurentSeries k) (a : F) (p : Polynomial k) :
    ι (aeval a p) = eval₂ ((τ).comp PowerSeries.C) (ι a) p := by
  have he : ι.toRingHom.comp (algebraMap k F) = (τ).comp PowerSeries.C := by
    ext c : 1
    change ι (algebraMap k F c) = τ (PowerSeries.C c)
    rw [ι.commutes,LaurentSeries.algebraMap_apply,ofPowerSeries_C]
  change ι.toRingHom (aeval a p) = _
  rw [aeval_def,hom_eval₂,he]
  rfl

theorem germ_eval_series (ι : F →ₐ[k] LaurentSeries k) (p : Polynomial k)
    {s : PowerSeries k} (ha : ι a = τ s) :
    ι (aeval a p) = τ (eval₂ PowerSeries.C s p) := by
  rw [germ_apply,ha,hom_eval₂]

theorem Row.jetEval_germ (b : Row k) (N : Fin n → Polynomial k)
    (hN : ∀ j, (N j).natDegree ≤ m) (ι : F →ₐ[k] LaurentSeries k)
    (hx : τ b.abscissa = τ b.scale * ι a) (hy : τ b.ordinate = τ b.scale * ι y)
    (he : f = ∑ i : Fin n, aeval a (N i) * y^i.val) :
    τ (b.jetEval m N) = τ b.scale ^ (m+n) * ι f := by
  rw [b.jetEval_apply N hN τ _ _ hx hy,he,map_sum]
  simp_rw [map_mul,germ_apply,map_pow]

#print axioms clearPole
#print axioms Row.jetEval_germ
end Buchi.S4.Window.NF.RR
