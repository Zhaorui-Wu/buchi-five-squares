import Mathlib

open MvPolynomial
namespace Buchi.S10
noncomputable section
variable (p : ℕ) [Fact p.Prime] {L : Type} [Field L]

def pointWitt (v : Fin 22 → L) : WittVector p L :=
  WittVector.mk p fun j => if hj : j < 22 then v ⟨j,hj⟩ else 0

def localVars (L : Type) [Field L] : WittVector p (MvPolynomial (Fin 22) L) :=
  WittVector.mk p fun j => if hj : j < 22 then X ⟨j,hj⟩ else 0

private def shiftBy (a : WittVector p L) :
    MvPolynomial (Fin 22) L →ₐ[L] MvPolynomial (Fin 22) L :=
  aeval fun i => (WittVector.map C a + localVars p L).coeff i.val

private theorem shift_cancel (a b : WittVector p L) (hab : b + a = 0) :
    (shiftBy p a).comp (shiftBy p b) = AlgHom.id L _ := by
  let φ := (shiftBy p a).toRingHom
  have hc : WittVector.map φ (WittVector.map C b) = WittVector.map C b := by
    apply WittVector.ext
    intro i
    simp [φ,shiftBy]
  have hx : WittVector.truncate 22 (WittVector.map φ (localVars p L)) =
      WittVector.truncate 22 (WittVector.map C a + localVars p L) := by
    apply TruncatedWittVector.ext
    intro i
    rw [WittVector.coeff_truncate,WittVector.coeff_truncate]
    simp only [WittVector.map_coeff,localVars,WittVector.coeff_mk,dite_eq_left i.isLt]
    simp [φ,shiftBy,localVars]
  have he : WittVector.truncate 22 (WittVector.map φ (WittVector.map C b + localVars p L)) =
      WittVector.truncate 22 (localVars p L) := by
    rw [map_add,hc,map_add,hx,← map_add,← add_assoc,← map_add,hab,map_zero,zero_add]
  apply MvPolynomial.algHom_ext
  intro i
  have h := congrArg (fun w => w.coeff i) he
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at h
  simp only [AlgHom.comp_apply,AlgHom.id_apply,shiftBy,aeval_X]
  refine h.trans ?_
  simp [localVars,i.isLt]

/-- Polynomial coordinates on a Witt vector centered at v. -/
def shiftLocal (v : Fin 22 → L) :
    MvPolynomial (Fin 22) L ≃ₐ[L] MvPolynomial (Fin 22) L :=
  AlgEquiv.ofAlgHom (shiftBy p (pointWitt p v)) (shiftBy p (-pointWitt p v))
    (shift_cancel p _ _ (neg_add_cancel _)) (shift_cancel p _ _ (add_neg_cancel _))


theorem shiftLocal_X (v : Fin 22 → L) (i : Fin 22) :
    shiftLocal p v (X i) =
      (WittVector.mk p (fun j => if hj : j < 22 then C (v ⟨j,hj⟩) else 0) +
        WittVector.mk p (fun j => if hj : j < 22 then X (⟨j,hj⟩ : Fin 22) else 0)).coeff i.val := by
  have hv : WittVector.map (C (σ := Fin 22)) (pointWitt p v) =
      WittVector.mk p (fun j => if hj : j < 22 then C (v ⟨j,hj⟩) else 0) := by
    apply WittVector.ext
    intro j
    by_cases h : j < 22 <;> simp [pointWitt,h]
  change shiftBy p (pointWitt p v) (X i) = _
  rw [shiftBy,aeval_X,hv]
  rfl

theorem shiftLocal_symm_X (v : Fin 22 → L) (i : Fin 22) :
    (shiftLocal p v).symm (X i) =
      (WittVector.map C (-pointWitt p v) + localVars p L).coeff i.val := by
  change shiftBy p (-pointWitt p v) (X i) = _
  rw [shiftBy,aeval_X]

theorem shiftLocal_center (v : Fin 22 → L) :
    constantCoeff (shiftLocal p v (X 0 - C (v 0))) = 0 := by
  have hc (r : L) : shiftLocal p v (C r) = C r := (shiftLocal p v).commutes r
  rw [map_sub,hc,shiftLocal_X]
  simp [WittVector.add_coeff_zero]

#print axioms shiftLocal_X
#print axioms shiftLocal_center
end
end Buchi.S10
