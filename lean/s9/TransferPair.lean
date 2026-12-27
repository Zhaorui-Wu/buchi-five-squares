import OldEmbed

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S9
noncomputable section
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]

/-- Relabel both vectors in the Witt addition polynomial, keeping the
    increment variables separate from their base points. -/
theorem oldEmbed_bind (f : MvPolynomial XY k) :
    rename slotEquiv (MvPolynomial.map (oldEmbed k)
      (isRelPrimeBind p (depInProof 2 22) k f)) =
      pairShift k 21 p (rename slotEquiv f) := by
  let φ : MvPolynomial XY (MvPolynomial XY k) →+* JetSlots k 21 :=
    (rename slotEquiv).toRingHom.comp (MvPolynomial.map (oldEmbed k))
  have hB (i : Fin 2) : WittVector.map φ (WittVector.map (C (σ := XY))
      (aevalIdentity p (depInProof 2 22) k i)) =
      baseWitt k 21 p (decide (i = 1)) := by
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff, aevalIdentity, baseWitt, WittVector.coeff_mk]
    by_cases hj : j < depInProof 2 22 i
    · rw [dite_eq_left hj]
      simp only [φ, RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_C, oldEmbed]
      erw [MvPolynomial.eval₂Hom_X']
      rfl
    · rw [dite_eq_right hj, map_zero, map_zero]
      change ¬ j < 22 at hj
      cases j with
      | zero => omega
      | succ j => simp [originSlot, coords, show ¬ j < 21 by omega]
  have hI (i : Fin 2) : WittVector.map φ
      (aevalIdentity p (depInProof 2 22) (MvPolynomial XY k) i) =
      incWitt k 21 p (decide (i = 1)) := by
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff, aevalIdentity, incWitt, WittVector.coeff_mk]
    by_cases hj : j < depInProof 2 22 i
    · rw [dite_eq_left hj, dite_eq_left (show j < 21+1 from hj)]
      simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      erw [MvPolynomial.map_X, rename_X]
      rfl
    · rw [dite_eq_right hj, dite_eq_right (show ¬ j < 21+1 from hj), map_zero]
  suffices φ.comp (isRelPrimeBind p (depInProof 2 22) k).toRingHom =
      (pairShift k 21 p).comp (rename slotEquiv).toRingHom from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [isRelPrimeBind, ev, φ, MvPolynomial.algebraMap_eq, oldEmbed, pairShift]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      isRelPrimeBind, ev, aeval_X, Pi.add_apply, Pt.map, rename_X, pairShift, eval₂Hom_X']
    have hsum : WittVector.map φ
        (WittVector.map (C (σ := XY)) (aevalIdentity p (depInProof 2 22) k i.1.1) +
          aevalIdentity p (depInProof 2 22) (MvPolynomial XY k) i.1.1) =
        baseWitt k 21 p (decide (i.1.1 = 1)) + incWitt k 21 p (decide (i.1.1 = 1)) := by
      rw [map_add, hB, hI]
    exact congrArg (fun z => z.coeff i.1.2) hsum

/-- Transfer a §8 Witt derivative to the same raw coefficient of the §9 pair. -/
theorem oldEmbed_D (I : XY →₀ ℕ) (f : MvPolynomial XY k) :
    oldEmbed k (D p k I f) =
      (pairShift k 21 p (rename slotEquiv f)).coeff (I.mapDomain slotEquiv) := by
  rw [← oldEmbed_bind, coeff_rename_mapDomain _ slotEquiv.injective, coeff_map]
  rfl

#print axioms oldEmbed_D
end
end Buchi.S9
