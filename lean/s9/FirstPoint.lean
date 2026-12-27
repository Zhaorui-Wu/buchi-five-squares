import ScaleKernel
import FlattenPair

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k E D : Type} [Field k] [Field E] [Field D] [Algebra E D]
    (p : ℕ) (r : (Slots k 21)[X] →+* E) (t : D)

def firstGround (k : Type) [Field k] : k →+* (Slots k 21)[X] :=
  C.comp (MvPolynomial.C.comp C)

def firstPoint : BoxSlots k 21 →+* MvPolynomial (Fin 21) D :=
  let φ := (algebraMap E D).comp r
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (φ.comp (firstGround k))) (fun
    | none => MvPolynomial.C t
    | some (false,i) =>
      MvPolynomial.C (t ^ (p^i.val) * φ (C (coords k 21 i.val)))
    | some (true,i) => Fin.cases (MvPolynomial.C (t * φ X)) MvPolynomial.X i)

theorem firstPoint_hom {f : BoxSlots k 21} {n : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous (hWeight p) f n) :
    baseY p (RingHom.id D) t (firstPoint p r t f) =
      MvPolynomial.C (t^n) * MvPolynomial.map (algebraMap E D)
        (MvPolynomial.map r (flattenPair k 21 f)) := by
  let α := (baseY p (RingHom.id D) t).comp (firstPoint p r t)
  let β := (MvPolynomial.map (algebraMap E D)).comp
    ((MvPolynomial.map r).comp (flattenPair k 21))
  rw [map_pow]
  apply weightedDilation α β (MvPolynomial.C t) _ _ hf
  · intro a
    simp [α,β,firstPoint,baseY,flattenPair,firstGround,pairC]
  · rintro (_|⟨b,i⟩)
    · simp [α,β,firstPoint,baseY,flattenPair,hWeight]
    cases b
    · simp [α,β,firstPoint,baseY,flattenPair,hWeight,rawWt,originSlot]
    · cases i using Fin.cases with
      | zero => simp [α,β,firstPoint,baseY,flattenPair,hWeight,rawWt,originSlot,coords]
      | succ i => simp [α,β,firstPoint,baseY,flattenPair,hWeight,rawWt,originSlot,coords,rawSide]

private theorem firstPoint_components (htt : Transcendental E t) (f : BoxSlots k 21)
    (hf : firstPoint p r t f = 0) :
    ∃ s : Finset ℕ, (∑ i ∈ s, MvPolynomial.weightedHomogeneousComponent
        (hWeight p) i f) = f ∧
      ∀ i ∈ s, MvPolynomial.map r (flattenPair k 21
        (MvPolynomial.weightedHomogeneousComponent (hWeight p) i f)) = 0 := by
  classical
  let A (i : ℕ) := MvPolynomial.weightedHomogeneousComponent (hWeight p) i f
  have hm := MvPolynomial.weightedHomogeneousComponent_finsupp (w := hWeight p) f
  let s := hm.toFinset
  have he : ∑ i ∈ s, A i = f := by
    have h := MvPolynomial.sum_weightedHomogeneousComponent (hWeight p) f
    rw [finsum_eq_sum _ hm] at h
    exact h
  refine ⟨s,he,scaled_independent t htt s (fun i =>
    MvPolynomial.map r (flattenPair k 21 (A i))) ?_⟩
  have ha (i : ℕ) : MvPolynomial.IsWeightedHomogeneous (hWeight p) (A i) i :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
  simp_rw [← firstPoint_hom p r t (ha _)]
  rw [← map_sum, ← map_sum, he, hf, map_zero]

theorem firstPoint_ker {F : k[X][X]} (hker : ∀ a, r a = 0 ↔ F.map MvPolynomial.C ∣ a)
    (htt : Transcendental E t) (H : BoxSlots k 21) (d : ℕ) (hp : Prime H)
    (hd : MvPolynomial.IsWeightedHomogeneous (hWeight p) H d)
    (hF : flattenPair k 21 H = MvPolynomial.C (F.map MvPolynomial.C))
    (hz : ¬ MvPolynomial.X none ∣ H) :
    ∀ f, firstPoint p r t f = 0 ↔ H ∣ f := by
  have hx : ¬ H ∣ MvPolynomial.X none :=
    fun h => hz (hp.associated_of_dvd MvPolynomial.X_prime h).symm.dvd
  intro f
  constructor
  · intro hf
    obtain ⟨s,he,hs⟩ := firstPoint_components p r t htt f hf
    rw [← he]
    apply Finset.dvd_sum
    intro i hi
    let A := MvPolynomial.weightedHomogeneousComponent (hWeight p) i f
    have ha : MvPolynomial.IsWeightedHomogeneous (hWeight p) A i :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
    by_contra hn
    have hu := (MvPolynomial.C_dvd_iff_map_hom_eq_zero r _ hker (flattenPair k 21 A)).mpr (hs i hi)
    rw [← hF] at hu
    have hv := map_dvd (unpackPair k 21) hu
    rw [unpack_flatten,unpack_flatten] at hv
    exact dehomAtOne_not_dvd none rfl hp ha hd hn hx hv
  · rintro ⟨g,rfl⟩
    have hzero : firstPoint p r t H = 0 := by
      apply baseY_injective p t htt.ne_zero
      rw [firstPoint_hom p r t hd, hF, MvPolynomial.map_C,
        (hker _).mpr (dvd_refl _), map_zero, map_zero, mul_zero, map_zero]
    rw [map_mul, hzero, zero_mul]

#print axioms firstPoint_ker
end
end Buchi.S9
