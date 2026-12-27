import Mathlib.RingTheory.AlgebraicIndependent.Basic

open MvPolynomial
namespace Buchi.S9

/-- Rescaling each parameter by a nonzero scalar preserves independence:
    the substitution on the polynomial ring has the inverse rescaling. -/
theorem independent_scale {D L I : Type*} [Field D] [Field L] [Algebra D L]
    {M : I → L} (hM : AlgebraicIndependent D M) (a : I → D) (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent D (fun i => M i * algebraMap D L (a i)) := by
  let φ : MvPolynomial I D →ₐ[D] MvPolynomial I D := aeval fun i => X i * C (a i)
  let ψ : MvPolynomial I D →ₐ[D] MvPolynomial I D := aeval fun i => X i * C (a i)⁻¹
  have hinv : ψ.comp φ = AlgHom.id D _ := by
    ext i
    simp [φ, ψ, mul_assoc]
    rw [← map_mul, inv_mul_cancel₀ (ha i), map_one, mul_one]
  have hφ : Function.LeftInverse ψ φ := fun q => DFunLike.congr_fun hinv q
  have he : aeval (R := D) (fun i => M i * algebraMap D L (a i)) =
      (aeval M).comp φ := by
    ext i
    simp [φ]
  rw [AlgebraicIndependent, he, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.mp hM).comp hφ.injective

#print axioms independent_scale
end Buchi.S9
