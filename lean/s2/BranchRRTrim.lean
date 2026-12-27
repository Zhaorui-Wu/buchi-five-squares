import FourLocalCubic
import BranchRRGerm

/-! Trivialize each difference in the same local coordinate as the
projected plane cubic. The common unit is w divided by its initial power
of X. The order of S can be negative; the comparison is Laurent-valued. -/
open AlgebraicFunctionFields.V
namespace Buchi.S2
open FourBranch
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "emb" => HahnSeries.ofPowerSeries ℤ k
variable {D : Type} [Field D] [Algebra k D]

theorem rr_trim (S : Dv k D) (p : valuationSubringInProof k D)
    (ι : D →ₐ[k] LaurentSeries k) (ho : ∀ x ≠ 0, (ι x).order = p.valuationIdentity x)
    (w : PowerSeries k) (h : ℕ) (hs : S p = (w.order.toNat : ℤ) - h)
    (a : pImpl S) (f : PowerSeries k) (hv : Van f h)
    (he : emb f = emb w * ι a.val) :
    w.divXPowOrder * rrGerm S p ι ho a = trim f h := by
  apply mul_left_cancel₀ (pow_ne_zero h (PowerSeries.X_ne_zero (R := k)))
  rw [trim_eq hv]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul,map_mul,rrGerm_spec,he]
  have ht : emb (PowerSeries.X^h) * HahnSeries.single (S p) 1 = emb (PowerSeries.X ^ w.order.toNat) := by
    rw [HahnSeries.ofPowerSeries_X_pow,HahnSeries.ofPowerSeries_X_pow,
      HahnSeries.single_mul_single,one_mul,show (h:ℤ)+S p = (w.order.toNat:ℤ) by omega]
  calc
    _ = (emb (PowerSeries.X^h) * HahnSeries.single (S p) 1) * emb w.divXPowOrder * ι a.val := by ac_rfl
    _ = _ := by rw [ht,← map_mul,PowerSeries.X_pow_order_mul_divXPowOrder]

#print axioms rr_trim
end
end Buchi.S2
