import SecondFlatten
import ScaledVertical
import ScaleIndependent

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k E D : Type} [Field k] [Field E] [Field D] [Algebra k E] [Algebra E D]
    (p : ℕ) (x v : E) (t : D)

/-- The generic point of the homogeneous cone over the plane curve.
    Only z, x and v are specialized; the 21 positive slots remain free. -/
def scalePoint : SecondSlots k →+* MvPolynomial (Fin 21) D :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap E D).comp (algebraMap k E))) (fun
      | none => MvPolynomial.C t
      | some none => MvPolynomial.C (t^(p^21) * algebraMap E D v)
      | some (some none) => MvPolynomial.C (t * algebraMap E D x)
      | some (some (some j)) => MvPolynomial.X j)

/-- Simultaneously scaling the remaining slots separates out the full
    homogeneous weight, with the affine evaluation as its coefficient. -/
theorem scalePoint_hom {f : SecondSlots k} {n : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous (secondWeight p) f n) :
    baseY p (RingHom.id D) t (scalePoint p x v t f) =
      MvPolynomial.C (t^n) * MvPolynomial.map (algebraMap E D)
        (curveValue (aeval (R := k) x).toRingHom v (flattenSecond k f)) := by
  let α := (baseY p (RingHom.id D) t).comp (scalePoint (k := k) p x v t)
  let β := (MvPolynomial.map (algebraMap E D)).comp
    ((curveValue (aeval (R := k) x).toRingHom v).comp (flattenSecond k))
  rw [map_pow]
  apply weightedDilation α β (MvPolynomial.C t) _ _ hf
  · intro a
    simp [α,β,scalePoint,baseY,curveValue,flattenSecond]
  · rintro (_|(_|(_|j))) <;>
      simp [α,β,scalePoint,baseY,curveValue,flattenSecond,secondWeight,rawSide]

theorem baseY_injective (ht : t ≠ 0) : Function.Injective (baseY p (RingHom.id D) t) := by
  have hi : (baseY p (RingHom.id D) t⁻¹).comp (baseY p (RingHom.id D) t) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [baseY]
    · intro i
      simp only [baseY, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_mul,
        MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, map_one, one_mul]
  exact Function.LeftInverse.injective
    (g := baseY p (RingHom.id D) t⁻¹) (DFunLike.congr_fun hi)

private theorem scalePoint_components (htt : Transcendental E t) (f : SecondSlots k)
    (hf : scalePoint p x v t f = 0) :
    ∃ s : Finset ℕ, (∑ i ∈ s, MvPolynomial.weightedHomogeneousComponent
        (secondWeight p) i f) = f ∧
      ∀ i ∈ s, curveValue (aeval (R := k) x).toRingHom v (flattenSecond k
        (MvPolynomial.weightedHomogeneousComponent (secondWeight p) i f)) = 0 := by
  classical
  let A (i : ℕ) := MvPolynomial.weightedHomogeneousComponent (secondWeight p) i f
  have hm := MvPolynomial.weightedHomogeneousComponent_finsupp (w := secondWeight p) f
  let s := hm.toFinset
  have he : ∑ i ∈ s, A i = f := by
    have h := MvPolynomial.sum_weightedHomogeneousComponent (secondWeight p) f
    rw [finsum_eq_sum _ hm] at h
    exact h
  refine ⟨s,he,scaled_independent t htt s (fun i =>
    curveValue (aeval (R := k) x).toRingHom v (flattenSecond k (A i))) ?_⟩
  have ha (i : ℕ) : MvPolynomial.IsWeightedHomogeneous (secondWeight p) (A i) i :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
  simp_rw [← scalePoint_hom p x v t (ha _)]
  rw [← map_sum, ← map_sum, he, hf, map_zero]

/-- The transcendental cone coordinate introduces no extra equations:
    the full kernel, not just its homogeneous part, is the curve ideal. -/
theorem scalePoint_ker (p : ℕ) (c : k[X][X]) (x v : E)
    (hker : ∀ f : k[X][X], eval₂RingHom (aeval (R := k) x).toRingHom v f = 0 ↔
      curveStar (p^21) c ∣ f)
    (t : D) (htt : Transcendental E t) (H : SecondSlots k) (d : ℕ) (hp : Prime H)
    (hd : MvPolynomial.IsWeightedHomogeneous (secondWeight p) H d)
    (hF : flattenSecond k H = (curveStar (p^21) c).map MvPolynomial.C)
    (hz : ¬ MvPolynomial.X none ∣ H) :
    ∀ f, scalePoint (k := k) p x v t f = 0 ↔ H ∣ f := by
  have hx : ¬ H ∣ MvPolynomial.X none :=
    fun h => hz (hp.associated_of_dvd MvPolynomial.X_prime h).symm.dvd
  intro f
  constructor
  · intro hf
    obtain ⟨s,he,hs⟩ := scalePoint_components p x v t htt f hf
    rw [← he]
    apply Finset.dvd_sum
    intro i hi
    let A := MvPolynomial.weightedHomogeneousComponent (secondWeight p) i f
    have ha : MvPolynomial.IsWeightedHomogeneous (secondWeight p) A i :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
    by_contra hn
    refine curveValue_ne_zero _ _ _ hker (flattenSecond k A) ?_ (hs i hi)
    rw [← hF]
    intro hb
    have hu := map_dvd (unpackSecond k) hb
    rw [unpack_flatten_second, unpack_flatten_second] at hu
    exact dehomAtOne_not_dvd none rfl hp ha hd hn hx hu
  · rintro ⟨g,rfl⟩
    have hout : slotsOut ((curveStar (p^21) c).map MvPolynomial.C) =
        (MvPolynomial.C (curveStar (p^21) c) : MvPolynomial (Fin 21) k[X][X]) := by
      rw [slotsOut, coe_eval₂RingHom, eval₂_map, MvPolynomial.map_comp_C,
        ← eval₂_map,eval₂_at_apply,← eval₂_eq_eval_map,eval₂_C_X]
    have hzero : scalePoint p x v t H = 0 := by
      apply baseY_injective p t htt.ne_zero
      rw [scalePoint_hom p x v t hd, hF, curveValue_eq, hout, MvPolynomial.map_C,
        (hker _).mpr (dvd_refl _), map_zero, map_zero, mul_zero, map_zero]
    rw [map_mul, hzero, zero_mul]

#print axioms scalePoint_ker

end
end Buchi.S9
