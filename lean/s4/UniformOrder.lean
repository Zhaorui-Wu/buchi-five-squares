import UniformRing

open AlgebraicFunctionFields.V
namespace Buchi.S4
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (p : valuationSubringInProof k F)

theorem local_factor (x : localR p) (hx : x ≠ 0) :
    ∃ y : localR p, IsUnit y ∧ x = piR p ^ (p.valuationIdentity x).toNat * y := by
  have hx' : (x:F) ≠ 0 := fun h => hx (Subtype.ext h)
  let n := (p.valuationIdentity x).toNat
  have hn : (n:ℤ) = p.valuationIdentity x :=
    Int.toNat_of_nonneg ((p.vAddIffValuation _).mpr x.property)
  have hne := pow_ne_zero n p.withZeroIdentity.2.2
  have hv : p.valuationIdentity (p.u^n) = p.valuationIdentity x := by
    rw [← zpow_natCast,p.valuationIdentityIdentity,p.withZeroIdentity.2.1,mul_one,hn]
  have he : p.1 ((x:F)/p.u^n) = 1 := by
    rw [map_div₀,p.subtypeIdentity hx',p.subtypeIdentity hne,hv,div_self WithZero.exp_ne_zero]
  let y : localR p := ⟨(x:F)/p.u^n,he.le⟩
  have hm : (y:F)⁻¹ ∈ localR p := by
    rw [mem_localR,map_inv₀,show p.1 (y:F) = 1 from he,inv_one]
  refine ⟨y,isUnit_iff_exists_inv.mpr ⟨⟨_,hm⟩,Subtype.ext (mul_inv_cancel₀ (div_ne_zero hx' hne))⟩,?_⟩
  apply Subtype.ext
  change (x:F) = p.u^n * ((x:F)/p.u^n)
  rw [mul_div_cancel₀ _ hne]

theorem uniform_order (φ : localR p →ₐ[k] PowerSeries k) (hφ : φ (piR p) = PowerSeries.X)
    (x : localR p) (hx : x ≠ 0) : (φ x).order = ((p.valuationIdentity x).toNat : ℕ∞) := by
  obtain ⟨y,hy,he⟩ := local_factor p x hx
  conv_lhs => rw [he,map_mul,map_pow,hφ,PowerSeries.order_mul,PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit (hy.map φ),add_zero]

#print axioms uniform_order
end
end Buchi.S4
