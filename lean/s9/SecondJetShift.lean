import SecondJetInput

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section

variable {k E J : Type} [Field k] [Field E] [Algebra k E]
    (p : ℕ) [Fact p.Prime]

/-- Before passing to the curve, translate x and all Z by [t] and keep v. -/
def secondBaseShift (p : ℕ) [Fact p.Prime] (k : Type) [Field k] :
    (Slots k 21)[X] →+* (Slots k 21)[X][X] :=
  eval₂RingHom ((mapRingHom (C : Slots k 21 →+* (Slots k 21)[X])).comp
    (wittShift k 21 p)) (C (X : (Slots k 21)[X]))

def secondPoint (k : Type) [Field k] [Algebra k E] (x v : E) :
    (Slots k 21)[X] →+* MvPolynomial Vert E :=
  (curveValue (aeval (R := k) x).toRingHom v).comp (mapRingHom (toVert k))

private theorem second_shift_moved (x v : E) (i : Fin 21) :
    (mapRingHom (secondPoint k x v)) (secondBaseShift p k (C (MvPolynomial.X i))) =
      moved p x (vertIndex i) := by
  let φ := (mapRingHom (secondPoint k x v)).comp (mapRingHom C)
  have hZ : WittVector.map φ (WittVector.mk p (fun j => C (coords k 21 j))) =
      WittVector.map C (Arithmetic.WittCoordinateVanishing.Buchi06.coords p x) := by
    apply WittVector.ext
    intro j
    cases j with
    | zero => simp [φ, coords, Arithmetic.WittCoordinateVanishing.Buchi06.coords,
        secondPoint, curveValue, toVert]
    | succ j =>
      by_cases hj : j < 21 <;> simp [φ, coords,
        Arithmetic.WittCoordinateVanishing.Buchi06.coords, hj,
        secondPoint, curveValue, toVert, vertIndex]
      rfl
  have hX : φ X = X := by simp [φ]
  rw [secondBaseShift, coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,shiftPositive]
  change φ ((shifted k 21 p).coeff _) = _
  have hz : WittVector.map φ (shifted k 21 p) =
      WittVector.map C (Arithmetic.WittCoordinateVanishing.Buchi06.coords p x) +
      WittVector.teichmuller p X := by
    rw [shifted,map_add,hZ,WittVector.map_teichmuller,hX]
  exact congrArg (fun z => z.coeff (i.val+1)) hz

private theorem second_shift_base (x v : E) :
    (mapRingHom (secondPoint k x v)) (secondBaseShift p k (C (MvPolynomial.C X))) =
      C (MvPolynomial.C x) + X := by
  have he : wittShift k 21 p (MvPolynomial.C X) = C (MvPolynomial.C X) + X := by
    rw [wittShift,MvPolynomial.eval₂Hom_C,coe_eval₂RingHom,eval₂_X,shifted,
      WittVector.add_coeff_zero,WittVector.coeff_mk,WittVector.teichmuller_coeff_zero]
    rfl
  simp [secondBaseShift, he, secondPoint, curveValue, toVert]

namespace SecondJetInput
variable {p} {x v : E} {G : (Slots k 21)[X]} (s : SecondJetInput p x v G J)

/-- No unitality assumption on the representatives τ is needed. -/
private theorem fixed_power [CharP E p] (u : MvPolynomial Vert E) :
    X^(p^21) ∣ s.τ (u^(p^21)) - C (u^(p^21)) := by
  have hp := pow_pos (Fact.out : p.Prime).pos 21
  have h := vertical_product (p^21) s.τ s.hm u u (p^21-1)
  rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hp] at h
  have hd : X ∣ s.τ u - C u := by rw [X_dvd_iff, coeff_sub, s.h0, coeff_C_zero, sub_self]
  have he := pow_dvd_pow_of_dvd hd (p^21)
  rw [sub_pow_char_pow _ _ 21 (p := p), ← map_pow] at he
  simpa only [sub_add_sub_cancel] using dvd_add h he

variable [CharP k p] [PerfectRing k p] [CharP E p]

/-- Even though the coefficient field need not be perfect, the ground
    field is perfect. Its elements are fixed by τ through order P−1. -/
private theorem fixed_ground (a : k) :
    X^(p^21) ∣ s.τ (MvPolynomial.C (algebraMap k E a)) -
      C (MvPolynomial.C (algebraMap k E a)) := by
  obtain ⟨b,hb⟩ := (bijective_iterateFrobenius k p 21).surjective a
  rw [← hb,iterateFrobenius_def,map_pow,map_pow]
  exact s.fixed_power _

theorem shift_specialize (f : (Slots k 21)[X]) :
    X^(p^21) ∣ s.τ (secondPoint k x v f) - (secondBaseShift p k f).map
      (secondPoint k x v) := by
  let A := MvPolynomial Vert E
  let I : Ideal A[X] := Ideal.span {X^(p^21)}
  let q := Ideal.Quotient.mk I
  have he (a b : A[X]) : q a = q b ↔ X^(p^21) ∣ a - b := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  let θ : A →+* A[X] ⧸ I := {
    toFun := fun a => q (s.τ a)
    map_zero' := by
      have h := s.fixed_ground 0
      simp only [map_zero] at h
      rw [← map_zero q]
      exact (he _ _).mpr h
    map_one' := by
      have h := s.fixed_ground 1
      simp only [map_one] at h
      rw [← map_one q]
      exact (he _ _).mpr h
    map_add' := fun a b => ((he _ _).mpr (s.ha a b)).trans (map_add q _ _)
    map_mul' := fun a b => ((he _ _).mpr (s.hm a b)).trans (map_mul q _ _) }
  apply (he _ _).mp
  suffices θ.comp (secondPoint k x v) =
      (q.comp (mapRingHom (secondPoint k x v))).comp (secondBaseShift p k)
      from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro z
    suffices (θ.comp (secondPoint k x v)).comp C =
        ((q.comp (mapRingHom (secondPoint k x v))).comp (secondBaseShift p k)).comp C
        from DFunLike.congr_fun this z
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simpa [secondPoint,curveValue,toVert,secondBaseShift,wittShift,θ]
          using (he _ _).mpr (s.fixed_ground a)
      · simp only [RingHom.comp_apply]
        rw [second_shift_base]
        simpa [secondPoint,curveValue,toVert,θ] using (he _ _).mpr s.hx
    · intro i
      simp only [RingHom.comp_apply]
      rw [second_shift_moved]
      simpa [secondPoint,curveValue,toVert,θ] using (he _ _).mpr (s.hY (vertIndex i))
  · simpa [secondPoint,curveValue,toVert,secondBaseShift,θ] using (he _ _).mpr s.hv

theorem shift_coeff (f : (Slots k 21)[X]) (n : ℕ) (hn : n < p^21) :
    (s.τ (secondPoint k x v f)).coeff n =
      secondPoint k x v ((secondBaseShift p k f).coeff n) := by
  have h := X_pow_dvd_iff.mp (s.shift_specialize f) n hn
  rwa [coeff_sub,sub_eq_zero,coeff_map] at h

#print axioms shift_coeff
end SecondJetInput
end
end Buchi.S9
