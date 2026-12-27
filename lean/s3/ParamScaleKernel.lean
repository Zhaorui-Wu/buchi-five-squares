import ParamScaleRows

open AlgebraicFunctionFields.V Buchi.S4 MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

def overKA (F : Binary) := MvPolynomial.map (algebraMap ℤ KA) F

variable {F : Binary} {n : ℕ} {x y : ℚ}

private theorem scaled_map (F : Binary) (x y : ℚ) (i : SampleIndex n) :
    algebraMap ℚ KA (scaled F x y i) = (overKA F).coeff i.val * weight x y i := by
  simp only [overKA, scaled, weight, coeff_map, map_mul, map_pow, map_intCast, eq_intCast]

theorem unscale (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : (overKA F).totalDegree = n) (c : SampleIndex n → KA) :
    (∃ b : KA, samplePolynomial (rescale x y c) = b • overKA F) ↔
    ∃ b : KA, c = b • (fun i : SampleIndex n => algebraMap ℚ KA (scaled F x y i)) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    funext i
    have hi := sampleCoeff (rescale x y c) i
    rw [hb, coeff_smul, smul_eq_mul, rescale, eq_div_iff (weight_ne hx hy i)] at hi
    rw [Pi.smul_apply, smul_eq_mul, scaled_map, ← mul_assoc]
    exact hi.symm
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    have hb : rescale x y (b • (fun i : SampleIndex n => algebraMap ℚ KA (scaled F x y i))) =
        sampleCoeffs (b • overKA F) n := by
      funext i
      rw [rescale, Pi.smul_apply, smul_eq_mul, scaled_map, ← mul_assoc,
        mul_div_cancel_right₀ _ (weight_ne hx hy i), sampleCoeffs, coeff_smul, smul_eq_mul]
    rw [hb, sampleInvert ((totalDegree_smul_le _ _).trans hd.le)]

variable {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
  {A : Fractions} {t : E} {v : Fin 2 → E}

private lemma regularPlace (v : Fin 2 → E) :
    ∃ P : valuationSubringInProof KA E, ∀ i, P.1 (v i) ≤ 1 := by
  classical
  let S := Finset.univ.biUnion fun i => (natDegreeBound KA (v i)).support
  obtain ⟨P,hP⟩ := Infinite.exists_notMem_finset S
  refine ⟨P, fun i => (P.vAddIffValuation _).mp ?_⟩
  have h : P ∉ (natDegreeBound KA (v i)).support :=
    fun h => hP (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  rw [Finsupp.notMem_support_iff, valuationIdentityIdentity_3] at h
  exact h.ge

def Graph (A : Fractions) (F : Binary) (x y : ℚ) (t : E) (v : Fin 2 → E) : Prop :=
  Transcendental KA t ∧ Transcendental KA (v 0) ∧
  aeval v (overKA F) = 0 ∧
  Polynomial.aeval t A.q ≠ 0 ∧ Polynomial.aeval t A.s ≠ 0 ∧
  v 0 * Polynomial.aeval t A.q =
    algebraMap KA E (algebraMap ℚ KA x) * Polynomial.aeval t A.p ∧
  v 1 * Polynomial.aeval t A.s =
    algebraMap KA E (algebraMap ℚ KA y) * Polynomial.aeval t A.r

theorem kernelLine (hx : x ≠ 0) (hy : y ≠ 0) (hi : Irreducible (overKA F))
    (hd : (overKA F).totalDegree = n) (hg : Graph A F x y t v) (c : SampleIndex n → KA) :
    (mat A n).mulVec c = 0 ↔
      ∃ b : KA, c = b • (fun i : SampleIndex n => algebraMap ℚ KA (scaled F x y i)) := by
  obtain ⟨ht,ht',he,hq,hs,hp,hr⟩ := hg
  have hc : common A t n ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hs)
  rw [combineZero, ← unscale hx hy hd]
  constructor
  · intro h
    have hz := combined_eval A hx hy hp hr c
    rw [h, map_zero] at hz
    obtain ⟨P,hP⟩ := regularPlace v
    exact smallRelation ht' P hP hi he ((sampleDegree _).trans hd.ge)
      ((mul_eq_zero.mp hz.symm).resolve_left hc)
  · rintro ⟨b,hb⟩
    by_contra hn
    apply ht
    refine ⟨_,hn,?_⟩
    rw [combined_eval A hx hy hp hr, hb, map_smul, he, smul_zero, mul_zero]

#print axioms kernelLine
end Buchi.S3.Param
