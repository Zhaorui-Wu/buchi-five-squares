import ParameterRatioColumns

/-! Evaluation and recovery of the original variable from the chosen quotient. -/
namespace Buchi.S3

open Polynomial IntermediateField

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {t : L} {p q : k[X]}

theorem LieRatio.eval (h : LieRatio p q) (ht : Transcendental k t) :
    aeval t q ≠ 0 ∧ ∃ u v w z : k, u*z-v*w ≠ 0 ∧
      algebraMap k L w*t + algebraMap k L z ≠ 0 ∧
      aeval t p / aeval t q = (algebraMap k L u*t + algebraMap k L v) /
        (algebraMap k L w*t + algebraMap k L z) := by
  obtain ⟨hq, u, v, w, z, hd, he⟩ := h
  have hq' : aeval t q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hq
  have hh := congrArg (aeval t) he
  simp only [map_mul, map_add, aeval_C, aeval_X] at hh
  have hn : algebraMap k L w*t + algebraMap k L z ≠ 0 := by
    intro hw
    rw [hw, mul_zero] at hh
    have hu := (mul_eq_zero.mp hh.symm).resolve_left hq'
    apply (map_ne_zero_iff _ (algebraMap k L).injective).mpr hd
    rw [map_sub, map_mul, map_mul]
    linear_combination algebraMap k L u * hw - algebraMap k L w * hu
  refine ⟨hq', u, v, w, z, hd, hn, (div_eq_div_iff hq' hn).mpr ?_⟩
  rw [hh, mul_comm]

theorem LieRatio.generator (h : LieRatio p q) (ht : Transcendental k t) :
    let r := aeval t p / aeval t q
    Transcendental k r ∧ k⟮r⟯ = k⟮t⟯ := by
  intro r
  obtain ⟨_, u, v, w, z, hd, hn, (he : r = _)⟩ := h.eval ht
  let f := algebraMap k L
  have hmul : r * (f w*t + f z) = f u*t + f v := (eq_div_iff hn).mp he
  have hs : (r*f w - f u)*t = f v - r*f z := by linear_combination hmul
  have hn' : r*f w - f u ≠ 0 := by
    intro hw
    rw [hw, zero_mul] at hs
    apply (map_ne_zero_iff f f.injective).mpr hd
    rw [map_sub, map_mul, map_mul]
    linear_combination -f z * hw + f w * hs
  have heq : k⟮r⟯ = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff, he]
      exact div_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _))
        (IntermediateField.algebraMap_mem _ _)) (add_mem
          (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _))
    · rw [adjoin_simple_le_iff, (eq_div_iff hn').mpr ((mul_comm t _).trans hs)]
      exact div_mem (sub_mem (IntermediateField.algebraMap_mem _ _)
          (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
        (sub_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
  refine ⟨?_, heq⟩
  intro hr
  have halg : k⟮r⟯ ≤ algebraicClosure k L :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr hr)
  rw [heq, adjoin_simple_le_iff] at halg
  exact ht (mem_algebraicClosure_iff.mp halg)

/-- The rational quotient remains nondegenerate over the geometric coefficient field. -/
theorem LieRatio.map {K : Type*} [Field K] (h : LieRatio p q) (f : k →+* K) :
    LieRatio (p.map f) (q.map f) := by
  obtain ⟨hq,u,v,w,z,hd,he⟩ := h
  refine ⟨(Polynomial.map_ne_zero_iff f.injective).mpr hq, f u, f v, f w, f z, ?_, ?_⟩
  · simpa only [map_sub, map_mul] using (map_ne_zero_iff _ f.injective).mpr hd
  · simpa only [Polynomial.map_mul, Polynomial.map_add, map_C, map_X] using
      congrArg (Polynomial.map f) he

theorem LieRatio.generator_over {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] (h : LieRatio p q) (ht : Transcendental K t) :
    let r := aeval t p / aeval t q
    Transcendental K r ∧ K⟮r⟯ = K⟮t⟯ := by
  simpa only [aeval_map_algebraMap] using (h.map (algebraMap k K)).generator ht

theorem aeval_liePoly (t : L) {a : ℕ} (v : Fin (a+1) → k) :
    aeval t (liePoly v) = ∑ i, algebraMap k L (v i) * t^i.val := by
  simp [liePoly]

#print axioms LieRatio.generator_over

end Buchi.S3
