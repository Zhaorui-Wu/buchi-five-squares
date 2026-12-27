import TraceRankOrder
import TraceRankCramer

open Polynomial
open HahnSeries (ofPowerSeries ofPowerSeries_injective)
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra k F]
  {a f : F} {e d r : ℕ} {g : PowerSeries k}
local notation "τ" => ofPowerSeries ℤ k

/-- Above a finite discriminant root each copy of X-α contributes
exactly e powers of the local parameter. -/
theorem finite_dvd (φ : K →+* k) (Δ : Polynomial K) (α : K)
    (ι : F →ₐ[k] LaurentSeries k)
    (hx : ι a = τ (PowerSeries.C (φ α) + PowerSeries.X^e))
    (hf : 0 ≤ (ι f).order) (hg : τ g = ι (aeval a (Δ.map φ) * f)) :
    PowerSeries.X ^ (e * rootMultiplicity α Δ) ∣ g := by
  let s : PowerSeries k := PowerSeries.C (φ α) + PowerSeries.X^e
  let ψ := eval₂RingHom PowerSeries.C s
  have hm := map_dvd (ψ.comp (mapRingHom φ)) (pow_rootMultiplicity_dvd Δ α)
  have he : ψ ((X-Polynomial.C α).map φ) = PowerSeries.X^e := by
    simp [ψ,s]
  rw [map_pow] at hm
  obtain ⟨u,hu⟩ := powerSeries_of_order hf
  have he' : g = ψ (Δ.map φ) * u := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [hg,map_mul,germ_eval_series ι _ hx,map_mul,hu]
    rfl
  rw [he',pow_mul,← he]
  exact dvd_mul_of_dvd_left hm _

#print axioms finite_dvd

/-- At infinity τ^e = 1/a. The reversed discriminant is regular;
the remaining shift clears the pole of f and gives the prescribed cut. -/
theorem infinity_dvd (Δ : Polynomial k) (hd : Δ.natDegree ≤ d)
    (ι : F →ₐ[k] LaurentSeries k) (hx : τ (PowerSeries.X^e) * ι a = 1)
    (hf : -(r:ℤ) ≤ (ι f).order)
    (hg : τ g = τ (PowerSeries.X^e) ^ d * ι (aeval a Δ * f)) :
    PowerSeries.X ^ (e*(d-Δ.natDegree)-r) ∣ g := by
  by_cases hr : r ≤ e*(d-Δ.natDegree)
  · have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hi : ι a⁻¹ = τ (PowerSeries.X^e) := by
      rw [map_inv₀,← eq_inv_of_mul_eq_one_left hx]
    obtain ⟨u,hu⟩ := clearPole hf
    let v := eval₂ PowerSeries.C (PowerSeries.X^e) (reflect Δ.natDegree Δ)
    have hv : τ v = τ (PowerSeries.X^e)^Δ.natDegree * ι (aeval a Δ) := by
      rw [show τ v = _ from (germ_eval_series ι _ hi).symm,
        reverse_eval ha Δ le_rfl,map_mul,map_pow,hi]
    refine ⟨v * u,?_⟩
    apply ofPowerSeries_injective (Γ := ℤ)
    have hh : τ (PowerSeries.X^(e*(d-Δ.natDegree)-r)) * τ (PowerSeries.X^r) *
        τ (PowerSeries.X^e)^Δ.natDegree = τ (PowerSeries.X^e)^d := by
      rw [← map_mul,← pow_add,Nat.sub_add_cancel hr,pow_mul,map_pow _ _ (d-_),
        ← pow_add,Nat.sub_add_cancel hd]
    rw [hg,map_mul,map_mul,map_mul,hv,hu,← hh]
    ring
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hr),pow_zero]
    exact one_dvd _

#print axioms infinity_dvd
end Buchi.S4.Window.NF.RR
