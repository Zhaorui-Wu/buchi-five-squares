import Mathlib

/-! Descent of a rational function with invariant coefficients, preserving both degrees. -/

noncomputable section
namespace Buchi.S3.Param

open Polynomial

variable {K L : Type*} [Field K] [Field L]

/-- Change the coefficient field without moving the variable. -/
def ratMap (φ : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective φ φ.injective))

theorem ratMap_div (φ : K →+* L) (a b : K[X]) :
    ratMap φ (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) =
      algebraMap L[X] (RatFunc L) (a.map φ) / algebraMap L[X] (RatFunc L) (b.map φ) := by
  rw [ratMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

private theorem ratMap_cross (φ : K →+* L) (f : RatFunc K) :
    (ratMap φ f).num * f.denom.map φ = f.num.map φ * (ratMap φ f).denom := by
  apply (RatFunc.num_mul_eq_mul_denom_iff (f.monic_denom.map φ).ne_zero).mpr
  rw [← ratMap_div, RatFunc.num_div_denom]

/-- Coprimeness and the monic normalization survive extension of scalars. -/
@[simp] theorem ratMap_denom (φ : K →+* L) (f : RatFunc K) :
    (ratMap φ f).denom = f.denom.map φ := by
  have hc : IsCoprime (f.num.map φ) (f.denom.map φ) :=
    f.isCoprime_num_denom.map (Polynomial.mapRingHom φ)
  have hm := (f.monic_denom.map φ)
  refine eq_of_monic_of_dvd_of_natDegree_le hm (RatFunc.monic_denom _) ?_
    (natDegree_le_of_dvd ?_ hm.ne_zero)
  · apply hc.symm.dvd_of_dvd_mul_left
    rw [← ratMap_cross]
    exact dvd_mul_left _ _
  · apply (RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left
    rw [ratMap_cross]
    exact dvd_mul_left _ _

@[simp] theorem ratMap_num (φ : K →+* L) (f : RatFunc K) :
    (ratMap φ f).num = f.num.map φ := by
  have h := ratMap_cross φ f
  rw [ratMap_denom] at h
  exact mul_right_cancel₀ (f.monic_denom.map φ).ne_zero h

variable {k : Type*} [Field k] [CharZero k] [IsGalois ℚ k]

theorem poly_fixed (P : k[X])
    (hf : ∀ σ : k ≃ₐ[ℚ] k, P.map σ.toRingEquiv.toRingHom = P) :
    ∃ Q : ℚ[X], Q.map (algebraMap ℚ k) = P := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro n
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  exact (coeff_map σ.toRingEquiv.toRingHom n).symm.trans
    (congrArg (fun p : k[X] => p.coeff n) (hf σ))

/-- Galois-fixed parametrizations descend without increasing either degree. -/
theorem rat_fixed (f : RatFunc k)
    (hf : ∀ σ : k ≃ₐ[ℚ] k, ratMap σ.toRingEquiv.toRingHom f = f) :
    ∃ g : RatFunc ℚ, ratMap (algebraMap ℚ k) g = f ∧
      g.num.natDegree = f.num.natDegree ∧ g.denom.natDegree = f.denom.natDegree := by
  obtain ⟨a, ha⟩ := poly_fixed f.num (fun σ => by rw [← ratMap_num, hf σ])
  obtain ⟨b, hb⟩ := poly_fixed f.denom (fun σ => by rw [← ratMap_denom, hf σ])
  let g := algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b
  have hg : ratMap (algebraMap ℚ k) g = f := by
    unfold g
    rw [ratMap_div, ha, hb, RatFunc.num_div_denom]
  refine ⟨g, hg, ?_, ?_⟩
  · rw [← hg, ratMap_num, natDegree_map]
  · rw [← hg, ratMap_denom, natDegree_map]

#print axioms rat_fixed

end Buchi.S3.Param
