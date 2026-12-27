import Mathlib

/-! TwoRadicals §4. A nonzero small multiple of a radical from the
Minkowski box with radii M / sqrt(w b) in the inverse square part of
the radicand ideal. The bound does not depend on the size of b. -/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory
open scoped NNReal ENNReal nonZeroDivisors Classical
namespace Buchi.S4
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Fr" => FractionalIdeal (𝓞 K)⁰ K
local notation "d" => Module.finrank ℚ K

private theorem minkowski_real (I : Frˣ) :
    (minkowskiBound K I).toReal ≤ (FractionalIdeal.absNorm I.val : ℝ) *
      Real.sqrt |(discr K:ℝ)| * 2^d := by
  classical
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have h := Rat.cast_nonneg (K := ℝ) |>.mpr (FractionalIdeal.absNorm_nonneg I.val)
  rw [ENNReal.toReal_ofReal h]
  gcongr
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by positivity) (by norm_num))

private theorem scaled_product (b : K) (M : ℝ) :
    ∏ w : InfinitePlace K, (M / Real.sqrt (w b)) ^ mult w =
      M^d / Real.sqrt |(Algebra.norm ℚ b : ℝ)| := by
  have hs (w : InfinitePlace K) : Real.sqrt (w b) ^ mult w =
      Real.sqrt (w b ^ mult w) := by
    have hw := apply_nonneg w b
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul, mul_comm (mult w), pow_mul, Real.sq_sqrt hw, Real.sq_sqrt (by positivity)]
  simp_rw [div_pow, hs]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
    ← Real.sqrt_prod _ (fun w _ => pow_nonneg (apply_nonneg w b) (mult w)), prod_eq_abs_norm]
  simp

private theorem scaled_box (b : K) (M : ℝ) (hM : 0 < M)
    (f : InfinitePlace K → ℝ≥0) (hf : ∀ w, (f w:ℝ) = M / Real.sqrt (w b)) :
    M^d / Real.sqrt |(Algebra.norm ℚ b:ℝ)| ≤ (volume (convexBodyLT K f)).toReal := by
  classical
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_prod,
    ← scaled_product]
  simp_rw [NNReal.coe_pow, hf]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun w _ => by positivity)
    (by exact_mod_cast one_le_convexBodyLTFactor K)

private theorem sqrt_norm_cancel (b : K) (I : Frˣ) (R : Ideal (𝓞 K))
    (h : I.val^2 * FractionalIdeal.spanSingleton (𝓞 K)⁰ b = (R : Fr)) :
    (FractionalIdeal.absNorm I.val:ℝ) * Real.sqrt |(Algebra.norm ℚ b:ℝ)| =
      Real.sqrt (Ideal.absNorm R:ℝ) := by
  have hn := congrArg FractionalIdeal.absNorm h
  rw [map_mul, map_pow, FractionalIdeal.absNorm_span_singleton,
    FractionalIdeal.coeIdeal_absNorm] at hn
  have he : (FractionalIdeal.absNorm I.val:ℝ)^2 * |(Algebra.norm ℚ b:ℝ)| =
      (Ideal.absNorm R:ℝ) := by exact_mod_cast hn
  rw [← he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)

/-- The radicand need not itself have small height. Assume the ideal
identity after removing a square; R need not even be squarefree. -/
theorem exists_scaled_radical (b : K) (hb : b ≠ 0) (I : Frˣ) (R : Ideal (𝓞 K))
    (h : I.val^2 * FractionalIdeal.spanSingleton (𝓞 K)⁰ b = (R : Fr))
    (M : ℝ) (hM : 0 < M)
    (hsize : 2^d * Real.sqrt |(discr K:ℝ)| * Real.sqrt (Ideal.absNorm R:ℝ) < M^d) :
    ∃ c ∈ I.val, c ≠ 0 ∧ IsIntegral ℤ (c^2*b) ∧
      ∀ ψ : K →+* ℂ, ‖ψ (c^2*b)‖ ≤ M^2 := by
  let f : InfinitePlace K → ℝ≥0 := fun w => ⟨M / Real.sqrt (w b), by positivity⟩
  have hlt : minkowskiBound K I < volume (convexBodyLT K f) := by
    by_contra! hle
    have h₁ := (scaled_box b M hM f (fun _ => rfl)).trans
      ((ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne hle).trans (minkowski_real I))
    have hp : 0 < |(Algebra.norm ℚ b:ℝ)| :=
      abs_pos.mpr (by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hb : Algebra.norm ℚ b ≠ 0))
    apply hsize.not_ge
    rw [← sqrt_norm_cancel b I R h]
    exact ((div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp h₁).trans_eq (by ring)
  obtain ⟨c,hc,hc₀,hc'⟩ := exists_ne_zero_mem_ideal_lt K I hlt
  refine ⟨c,hc,hc₀,?_,(InfinitePlace.le_iff_le _ _).mp ?_⟩
  · have hcR : c^2*b ∈ (R : Fr) := by
      rw [← h, sq, sq]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hc hc)
        (FractionalIdeal.mem_spanSingleton_self _ b)
    obtain ⟨z,_,hz⟩ := (FractionalIdeal.mem_coeIdeal _).mp hcR
    rw [← hz]
    exact z.isIntegral_coe
  · intro w
    have hw : 0 < w b := InfinitePlace.pos_iff.mpr hb
    have hh : w c * Real.sqrt (w b) ≤ M :=
      ((lt_div_iff₀ (Real.sqrt_pos.mpr hw)).mp (hc' w)).le
    have hh' := pow_le_pow_left₀ (mul_nonneg (apply_nonneg w c) (Real.sqrt_nonneg _)) hh 2
    rwa [mul_pow,Real.sq_sqrt hw.le,← map_pow,← map_mul] at hh'

theorem scale_of_square_part (b : 𝓞 K) (hb : b ≠ 0) (J R : Ideal (𝓞 K))
    (h : Ideal.span {b} = J^2 * R) (M : ℝ) (hM : 0 < M)
    (hsize : 2^d * Real.sqrt |(discr K:ℝ)| * Real.sqrt (Ideal.absNorm R:ℝ) < M^d) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral ℤ (c^2*b) ∧ ∀ ψ : K →+* ℂ, ‖ψ (c^2*b)‖ ≤ M^2 := by
  have hJ : (J : Fr) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro hj
    apply hb
    apply Ideal.span_singleton_eq_bot.mp
    rw [h,hj]
    simp
  let I := (Units.mk0 (J:Fr) hJ)⁻¹
  have he : I.val^2 * FractionalIdeal.spanSingleton (𝓞 K)⁰ (b:K) = (R:Fr) := by
    change I.val^2 * FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b) = _
    rw [← FractionalIdeal.coeIdeal_span_singleton, h, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow, ← mul_assoc, ← mul_pow]
    simp [I,hJ]
  obtain ⟨c,_,hc⟩ := exists_scaled_radical (b:K) (RingOfIntegers.coe_ne_zero_iff.mpr hb)
    I R he M hM hsize
  exact ⟨c,hc⟩

#print axioms scale_of_square_part

end
end Buchi.S4
