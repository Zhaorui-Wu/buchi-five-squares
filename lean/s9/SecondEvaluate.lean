import SecondCoeff
import WittRows

/-! §9. Evaluation of the second-box polynomial in the chart z_hom = 1. -/
open scoped Polynomial
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S9
noncomputable section
variable {k E D : Type} [Field k] [Field E] [Algebra k E] [Field D]
    (p : ℕ) [Fact p.Prime]

/-- Reassemble the coefficient identities into the full vertical translation
in the indexing used by the Witt-coordinate polynomials. -/
private theorem second_bind (x v : E) (f : (Slots k 21)[X])
    (Q : MvPolynomial (Fin 21) (SecondSlots k))
    (hQ : ∀ b, flattenSecond k (Q.coeff b) = secondVertical p (incVert b) f) :
    rename vertIndex (MvPolynomial.map ((secondPoint k x v).comp (flattenSecond k)) Q) =
      isRelPrimeBind p (depInProof 1 21) E (secondPoint k x v f) := by
  apply MvPolynomial.ext
  intro I
  obtain ⟨b,rfl⟩ := Finsupp.mapDomain_surjective vertIndex.surjective I
  rw [coeff_rename_mapDomain _ vertIndex.injective, coeff_map, RingHom.comp_apply, hQ,
    secondVertical_point]
  rfl

/-- Evaluating the translated positive slots is addition of two Witt
vectors with zeroth coordinate zero. -/
private theorem second_bind_eval (g : E →+* D) (z u : Fin 21 → D) (F : MvPolynomial Vert E) :
    eval₂Hom (eval₂Hom g (z ∘ vertIndex.symm)) (u ∘ vertIndex.symm)
      (isRelPrimeBind p (depInProof 1 21) E F) =
    eval₂Hom g (fun j : Fin 21 => (positiveWitt p z + positiveWitt p u).coeff (j.val+1))
      (rename vertIndex.symm F) := by
  let θ := eval₂Hom (eval₂Hom g (z ∘ vertIndex.symm)) (u ∘ vertIndex.symm)
  let Z := WittVector.map C (aevalIdentity p (depInProof 1 21) E 0)
    (S := MvPolynomial Vert (MvPolynomial Vert E))
  let U := aevalIdentity p (depInProof 1 21) (MvPolynomial Vert E) 0
  have hz : positiveWitt p z = WittVector.verschiebung (WittVector.map θ Z) := by
    apply WittVector.ext
    intro j
    cases j with
    | zero => simp [positiveWitt]
    | succ j =>
      by_cases h : j < depInProof 1 21 0 <;>
        simp [positiveWitt, WittVector.verschiebung_coeff_succ, Z, θ, aevalIdentity, h]
      symm
      exact MvPolynomial.eval₂_X _ _ _
  have hu : positiveWitt p u = WittVector.verschiebung (WittVector.map θ U) := by
    apply WittVector.ext
    intro j
    cases j with
    | zero => simp [positiveWitt]
    | succ j =>
      by_cases h : j < depInProof 1 21 0 <;>
        simp [positiveWitt, WittVector.verschiebung_coeff_succ, U, θ, aevalIdentity, h]
      symm
      exact MvPolynomial.eval₂_X _ _ _
  let y := fun j : Fin 21 => (positiveWitt p z + positiveWitt p u).coeff (j.val+1)
  suffices θ.comp (isRelPrimeBind p (depInProof 1 21) E).toRingHom =
      (eval₂Hom g y).comp (rename vertIndex.symm).toRingHom from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [isRelPrimeBind, ev, θ, MvPolynomial.algebraMap_eq]
  · intro i
    have h0 : i.1.1 = 0 := Subsingleton.elim _ _
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      isRelPrimeBind, ev, aeval_X, Pi.add_apply, Pt.map, h0,
      rename_X, eval₂Hom_X', y, hz, hu, ← map_add, WittVector.verschiebung_coeff_succ]
    rfl

/-- At z_hom = 1 the row evaluates at the sum of the two positive Witt
vectors, with no restrictions on the two points or the base coordinates. -/
theorem second_eval (x v : E) (g : E →+* D) (z u : Fin 21 → D) (f : (Slots k 21)[X])
    (Q : MvPolynomial (Fin 21) (SecondSlots k))
    (hQ : ∀ b, flattenSecond k (Q.coeff b) = secondVertical p (incVert b) f) :
    let φ := (eval₂Hom g z).comp
      ((curveValue (Polynomial.aeval (R := k) x).toRingHom v).comp (flattenSecond k))
    eval₂Hom φ u Q =
      eval₂Hom g (fun j : Fin 21 => (positiveWitt p z + positiveWitt p u).coeff (j.val+1))
        (curveValue (Polynomial.aeval (R := k) x).toRingHom v f) := by
  intro φ
  let θ := eval₂Hom (eval₂Hom g (z ∘ vertIndex.symm)) (u ∘ vertIndex.symm)
  let ψ := (secondPoint k x v).comp (flattenSecond k)
  have hz : eval₂Hom g (z ∘ vertIndex.symm) =
      (eval₂Hom g z).comp (rename vertIndex.symm).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  have he : eval₂Hom φ u =
      θ.comp ((rename vertIndex).toRingHom.comp (MvPolynomial.map ψ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_C, θ, eval₂Hom_C, hz, ψ, secondPoint_rename]
      rfl
    · intro i
      simp [θ]
  rw [he]
  change θ (rename vertIndex (MvPolynomial.map ψ Q)) = _
  rw [second_bind p x v f Q hQ, second_bind_eval, secondPoint_rename]

#print axioms second_eval
end
end Buchi.S9
