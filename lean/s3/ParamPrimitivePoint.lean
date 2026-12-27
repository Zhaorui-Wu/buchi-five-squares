import ParamPrimitiveCore

/-! Base-point freeness over any characteristic-zero extension. -/

open Polynomial IsLocalization
open scoped nonZeroDivisors
noncomputable section
namespace Buchi.S3.Param

variable {K : Type*} [Field K] [CharZero K]

/-- A simultaneous root would give a simultaneous nonunit divisor in
ℤ[X], by applying Gauss's lemma to the primitive integral minimum polynomial. -/
theorem noAffineBasePoint {w u v : ℤ[X]} (hw : w ≠ 0)
    (hp : ∀ d : ℤ[X], d ∣ w → d ∣ u → d ∣ v → IsUnit d) (z : K)
    (h₁ : aeval z w = 0) (h₂ : aeval z u = 0) (h₃ : aeval z v = 0) : False := by
  have hd (f : ℤ[X]) (hf : aeval z f = 0) :
      minpoly ℚ z ∣ f.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd
    rwa [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ K).symm]
  have hne : minpoly ℚ z ≠ 0 := ne_zero_of_dvd_ne_zero
    ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).not.mpr hw) (hd w h₁)
  let T := integerNormalization ℤ⁰ (minpoly ℚ z)
  obtain ⟨b,hb,(he : T.map _ = _)⟩ := integerNormalization_spec ℤ⁰ (minpoly ℚ z)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, eq_intCast] at he
  have hc : T.primPart.map (algebraMap ℤ ℚ) ∣ minpoly ℚ z := by
    have hu : IsUnit (C (b:ℚ)) := (isUnit_iff_ne_zero.mpr
      (by exact_mod_cast nonZeroDivisors.ne_zero hb : (b:ℚ) ≠ 0)).map (C : ℚ →+* ℚ[X])
    apply (Polynomial.map_dvd (algebraMap ℤ ℚ) T.primPart_dvd).trans
    rw [he]
    exact (mul_dvd_right_iff_isUnit hne).mpr hu
  have h (f : ℤ[X]) (hf : aeval z f = 0) : T.primPart ∣ f :=
    T.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hc.trans (hd f hf))
  exact minpoly.not_isUnit ℚ z <|
    isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hne
      (hp _ (h w h₁) (h u h₂) (h v h₃))

omit [CharZero K] in
theorem evalFiniteChart {f : ℤ[X]} {a : ℕ} (hf : f.natDegree ≤ a)
    (x y : K) (hy : y ≠ 0) :
    MvPolynomial.aeval ![x,y] (f.homogenize a) = aeval (x/y) f * y^a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, ← homogenize_map,
    eval_homogenize (natDegree_map_le.trans hf) _ hy]
  rw [Polynomial.eval_map]
  rfl

omit [CharZero K] in
theorem evalInfinityChart (f : ℤ[X]) (a : ℕ) (x : K) :
    MvPolynomial.aeval ![x,0] (f.homogenize a) = (f.coeff a:K) * x^a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, ← homogenize_map]
  simp only [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
  rw [Finset.sum_eq_single_of_mem a (by simp)]
  · simp
  · intro i hi hne
    have h := Finset.mem_range.mp hi
    simp [zero_pow (by omega : a-i ≠ 0)]

end Buchi.S3.Param
