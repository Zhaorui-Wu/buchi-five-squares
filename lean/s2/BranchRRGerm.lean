import BranchRRMatrix
import BranchDist

/-! Trivialization of an arbitrary divisor at a place. The exponent may
be negative; multiplication by a Laurent monomial is therefore essential. -/
open AlgebraicFunctionFields.V Module HahnSeries
namespace Buchi.S2
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
local notation "emb" => ofPowerSeries ℤ k

variable (A : Dv k F) (p : valuationSubringInProof k F)
  (ι : F →ₐ[k] LaurentSeries k)
  (ho : ∀ x ≠ 0, (ι x).order = p.valuationIdentity x)

include ho in
theorem rrGerm_exists (x : pImpl A) :
    ∃ y : PowerSeries k, emb y = single (A p) 1 * ι x.val := by
  suffices h : 0 ≤ (single (A p) 1 * ι x.val).order from
    ⟨_,LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)⟩
  by_cases hz : x.val = 0
  · simp [hz]
  have h := (valuationIdentityIff_3 hz).mp x.property p
  rw [order_mul (single_ne_zero one_ne_zero) ((map_ne_zero ι).mpr hz),
    order_single one_ne_zero,ho _ hz]
  omega

def rrGerm : pImpl A →ₗ[k] PowerSeries k where
  toFun x := (rrGerm_exists A p ι ho x).choose
  map_add' x y := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(rrGerm_exists A p ι ho _).choose_spec,map_add,
      (rrGerm_exists A p ι ho x).choose_spec,(rrGerm_exists A p ι ho y).choose_spec,
      Submodule.coe_add,map_add,mul_add]
  map_smul' c x := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(rrGerm_exists A p ι ho _).choose_spec,Submodule.coe_smul_of_tower,Algebra.smul_def,
      map_mul,ι.commutes]
    change _ = emb (c • (rrGerm_exists A p ι ho x).choose)
    rw [PowerSeries.smul_eq_C_mul,map_mul,(rrGerm_exists A p ι ho x).choose_spec,
      ofPowerSeries_C,LaurentSeries.algebraMap_apply]
    ring

theorem rrGerm_spec (x : pImpl A) :
    emb (rrGerm A p ι ho x) = single (A p) 1 * ι x.val :=
  (rrGerm_exists A p ι ho x).choose_spec

theorem rrGerm_order (x : pImpl A) (hx : x.val ≠ 0) {n : ℕ}
    (hn : ∀ j : Fin n, PowerSeries.coeff j.val (rrGerm A p ι ho x) = 0) :
    (n : ℤ) ≤ A p + p.valuationIdentity x.val := by
  have hh : (n : ℕ∞) ≤ (rrGerm A p ι ho x).order :=
    PowerSeries.nat_le_order_iff.mpr (fun i hi => hn ⟨i,hi⟩)
  have hy : rrGerm A p ι ho x ≠ 0 := by
    apply (map_ne_zero_iff (emb) ofPowerSeries_injective).mp
    rw [rrGerm_spec]
    exact mul_ne_zero (single_ne_zero one_ne_zero) ((map_ne_zero ι).mpr hx)
  have he := branch_order _ hy
  rw [rrGerm_spec,order_mul (single_ne_zero one_ne_zero) ((map_ne_zero ι).mpr hx),
    order_single one_ne_zero,ho _ hx] at he
  rw [he]
  rw [← PowerSeries.coe_toNat_order hy] at hh
  exact_mod_cast hh

#print axioms rrGerm_order
end
end Buchi.S2
