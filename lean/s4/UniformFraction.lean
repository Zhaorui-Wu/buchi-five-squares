import UniformRing
import Mathlib.RingTheory.LaurentSeries

/-! The local parameter expansion extends to the function field.
The finite-order hypothesis supplies injectivity; subtraction of orders
then gives compatibility for arbitrary fractions. -/

open AlgebraicFunctionFields.V HahnSeries
namespace Buchi.S4
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (p : valuationSubringInProof k F)

instance localR_fractionRing : IsFractionRing (localR p) F := by
  apply IsFractionRing.of_field
  intro z
  by_cases hz : z ∈ localR p
  · exact ⟨⟨z,hz⟩,1,by rw [map_one,div_one]; rfl⟩
  have hi : z⁻¹ ∈ localR p := by
    rw [mem_localR,← p.vAddIffValuation,← zpow_neg_one,p.valuationIdentityIdentity]
    rw [mem_localR,← p.vAddIffValuation] at hz
    omega
  refine ⟨1,⟨z⁻¹,hi⟩,?_⟩
  rw [map_one,one_div]
  exact (inv_inv z).symm

private theorem uniform_coe_order {f : PowerSeries k} {n : ℕ}
    (h : f.order = (n : ℕ∞)) : (ofPowerSeries ℤ k f).order = n := by
  obtain ⟨hn,hl⟩ := PowerSeries.order_eq_nat.mp h
  have h₁ : (ofPowerSeries ℤ k f).coeff n ≠ 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact hn
  have hf : ofPowerSeries ℤ k f ≠ 0 := fun hz => h₁ (by rw [hz,coeff_zero])
  refine (order_le_of_coeff_ne_zero h₁).antisymm ((le_order_iff_forall hf).mpr ?_)
  intro j hj
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  · exact hl _ (by omega)

theorem uniform_fraction (φ : localR p →ₐ[k] PowerSeries k)
    (hφ : ∀ x : localR p, x ≠ 0 → (φ x).order = ((p.valuationIdentity x).toNat : ℕ∞)) :
    ∃ ι : F →ₐ[k] LaurentSeries k, (∀ a ≠ 0, (ι a).order = p.valuationIdentity a) ∧
      ∀ x : localR p, ι x = ofPowerSeries ℤ k (φ x) := by
  have hinj : Function.Injective φ := by
    intro a b hab
    by_contra h
    have he := hφ (a-b) (sub_ne_zero.mpr h)
    rw [map_sub,hab,sub_self,PowerSeries.order_zero] at he
    exact ENat.natCast_ne_top _ he.symm
  let g : localR p →ₐ[k] LaurentSeries k :=
    { toRingHom := (ofPowerSeries ℤ k).comp φ.toRingHom
      commutes' := fun c => by
        change ofPowerSeries ℤ k (φ (algebraMap k (localR p) c)) = _
        rw [φ.commutes,PowerSeries.algebraMap_apply,ofPowerSeries_C,LaurentSeries.algebraMap_apply]
        rfl }
  have hg : Function.Injective g := ofPowerSeries_injective.comp hinj
  let ι : F →ₐ[k] LaurentSeries k := IsFractionRing.liftAlgHom hg
  have hι (x : localR p) : ι x = ofPowerSeries ℤ k (φ x) :=
    IsFractionRing.lift_algebraMap (K := F) (g := g.toRingHom) hg x
  have ho (x : localR p) (hx : (x:F) ≠ 0) : (ι x).order = p.valuationIdentity x := by
    have hx' : x ≠ 0 := fun h => hx (congrArg Subtype.val h)
    rw [hι,uniform_coe_order (hφ x hx'),Int.toNat_of_nonneg ((p.vAddIffValuation _).mpr x.2)]
  refine ⟨ι,?_,hι⟩
  intro a ha
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (localR p) a
  have hy' : (y:F) ≠ 0 := fun hz =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hy) (Subtype.ext hz)
  have he' : a*(y:F) = (x:F) := (eq_div_iff hy').mp he.symm
  have hx : (x:F) ≠ 0 := he' ▸ mul_ne_zero ha hy'
  have hh := ho x hx
  rw [← he',map_mul,order_mul ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hy'),
    ho y hy',p.orderIdentity_2 ha hy'] at hh
  exact add_right_cancel hh

#print axioms localR_fractionRing
#print axioms uniform_fraction
end
end Buchi.S4
