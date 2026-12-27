import PlaneShift
import SecondBudget
import SecondJetLift

open Polynomial
namespace Buchi.S9
noncomputable section

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The truncated shift fixes both arguments x^P and v of the curve.
    No perfection hypothesis or choice of roots for the coefficients is needed. -/
theorem xPair_curve (c : k[X][X]) :
    X^(p^21) ∣ xPairShift k p (planeLift k p (curveStar (p^21) c)) -
      C (planeLift k p (curveStar (p^21) c)) := by
  let I : Ideal (PairSlots k 21)[X] := Ideal.span {X^(p^21)}
  let q := Ideal.Quotient.mk (R := (PairSlots k 21)[X]) I
  let φ := (planeLift k p).comp (mapRingHom (expand k (p^21)).toRingHom)
  have he (a b : (PairSlots k 21)[X]) : q a = q b ↔ X^(p^21) ∣ a - b := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply (he _ _).mp
  suffices (q.comp (xPairShift k p)).comp φ = (q.comp C).comp φ from
    DFunLike.congr_fun this c
  apply Polynomial.ringHom_ext
  · intro f
    suffices ((q.comp (xPairShift k p)).comp φ).comp C = ((q.comp C).comp φ).comp C from
      DFunLike.congr_fun this f
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ, xPair_C, yShift]
    · have hx : X ∣ xPairShift k p (planeLift k p (C X)) -
          C (planeLift k p (C X)) := by
        rw [X_dvd_iff, coeff_sub, xPair_C, coeff_map, yShift_coeff, hasseDeriv_zero',
          RingHom.comp_apply, coeff_C_zero, sub_self]
      have h := pow_dvd_pow_of_dvd hx (p^21)
      erw [sub_pow_char_pow (xPairShift k p (planeLift k p (C X))) _ 21 (p := p)] at h
      simp only [RingHom.comp_apply]
      apply (he _ _).mpr
      simpa [φ] using h
  · simp [φ, xPair_X]

private theorem coeff_mod_curve {R : Type} [CommRing R] {n j : ℕ} {F : R}
    {T Q L W : R[X]} (hj : j < n) (hf : X^n ∣ T - C F) (he : Q - L = T * W) :
    Q.coeff j - L.coeff j = F * W.coeff j := by
  have hv := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hf W) j hj
  rwa [sub_mul, coeff_sub, coeff_C_mul, ← he, coeff_sub, sub_eq_zero] at hv

/-- Taking a base jet of order below P preserves the same curve error.
    The multiplier of the translated bounded row is 1, of degree zero. -/
theorem second_base_row (c : k[X][X]) (U : (Slots k 21)[X])
    {s : Set (PairSlots k 21)} {d j : ℕ} (hj : j < p^21)
    (h : RowMod (pairScale k 21 p) s d (planeLift k p (curveStar (p^21) c))
      (slotLift k p U)) :
    RowMod (pairScale k 21 p) (derived (xPairShift k p) s (p^21-1)) d
      (planeLift k p (curveStar (p^21) c))
      (slotLift k p ((secondBaseShift p k U).coeff j)) := by
  obtain ⟨L,hL,W,hW⟩ := h
  have h1 : Fits (pairScale k 21 p) 0 1 := by
    simpa only [map_one] using shift_degree _ _ (xPair_comm k p) 1 0 (by simp)
  have hB := shift_bounded _ (xPair_comm k p) s j 0 1 h1 hL
  rw [one_mul, zero_add] at hB
  have hs : derived (xPairShift k p) s j ⊆ derived (xPairShift k p) s (p^21-1) := by
    rintro _ ⟨g,hg,i,hi,rfl⟩
    exact ⟨g,hg,i,by omega,rfl⟩
  refine ⟨_,bounded_weaken hs le_rfl hB,(xPairShift k p W).coeff j,?_⟩
  have hu : xPairShift k p (slotLift k p U) =
      (secondBaseShift p k U).map (slotLift k p) := xPair_second_expand k p U
  have ht := congrArg (xPairShift k p) hW
  rw [map_sub, map_mul, hu] at ht
  have hv := coeff_mod_curve hj (xPair_curve p c) ht
  rwa [coeff_map] at hv

#print axioms second_base_row

end
end Buchi.S9
