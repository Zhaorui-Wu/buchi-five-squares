import LocalShift
import SelectShift
import WittLocal

open MvPolynomial Buchi.S9
namespace Buchi.S10
noncomputable section
variable {k L : Type} [Field k] [Field L] (p : ℕ) [Fact p.Prime]
    (ρ : Slots k 21 →+* L) (v : Fin 22 → L)

private def sAxis : Fin 22 ↪ Increments 21 :=
  ⟨fun i => (true,i),fun _ _ h => congrArg Prod.snd h⟩

/-- Kill the first-vector increments and evaluate the original coordinates. -/
private def localProject : JetSlots k 21 →+* MvPolynomial (Fin 22) L :=
  (MvPolynomial.map ((eval v).comp (specializeS ρ))).comp
    (killCompl sAxis.injective).toRingHom

private theorem localProject_C (g : PairSlots k 21) :
    localProject ρ v (C g) = C (eval v (specializeS ρ g)) := by
  simp [localProject]

private theorem localProject_X (i : Fin 22) :
    localProject ρ v (X (true,i)) = X i := by
  have h : killCompl sAxis.injective (X (true,i) : JetSlots k 21) = X i := by
    change killCompl sAxis.injective (X (sAxis i) : JetSlots k 21) = X i
    simpa using killCompl_rename_app sAxis.injective
      (X i : MvPolynomial (Fin 22) (PairSlots k 21))
  simp [localProject,h]

private theorem localProject_false :
    WittVector.map (localProject ρ v) (incWitt k 21 p false) = 0 := by
  apply WittVector.ext
  intro j
  simp only [WittVector.map_coeff,incWitt,WittVector.coeff_mk,WittVector.zero_coeff]
  split
  · rename_i h
    have hn : ¬ ∃ y, sAxis y = (false,(⟨j,h⟩ : Fin 22)) := by rintro ⟨i,hi⟩; cases hi
    simp [localProject, killCompl, hn]
  · exact map_zero _

private theorem localProject_true :
    WittVector.map (localProject ρ v) (incWitt k 21 p true) =
      WittVector.mk p (fun j => if hj : j < 22 then X ⟨j,hj⟩ else 0) := by
  apply WittVector.ext
  intro j
  by_cases hj : j < 22 <;> simp [incWitt,hj,localProject_X]

private theorem localProject_base :
    WittVector.map (localProject ρ v) (baseWitt k 21 p true) =
      WittVector.mk p (fun j => if hj : j < 22 then C (v ⟨j,hj⟩) else 0) := by
  apply WittVector.ext
  intro j
  simp only [WittVector.map_coeff,baseWitt,WittVector.coeff_mk,localProject_C]
  by_cases hj : j < 22
  · rw [dite_eq_left hj,specializeS_slot ρ ⟨j,hj⟩,eval_X]
  · cases j with
    | zero => omega
    | succ j => simp [hj,originSlot,coords,show ¬ j < 21 by omega]

/-- The local translation is the full translation with first increments
    zero, evaluated at the original point in both vectors. -/
theorem local_shift_coeff (g : PairSlots k 21) (b : Fin 22 →₀ ℕ) :
    (shiftLocal p v (specializeS ρ g)).coeff b =
      eval v (specializeS ρ ((fullShift k p g).coeff (b.mapDomain (fun i => (true,i))))) := by
  have hc (a : L) : shiftLocal p v (C a) = C a := (shiftLocal p v).commutes a
  have he : (shiftLocal p v).toRingEquiv.toRingHom.comp (specializeS ρ) =
      (localProject ρ v).comp (fullShift k p) := by
    apply pair_ext
    · intro a
      change shiftLocal p v (specializeS ρ (pairC k 21 a)) =
        localProject ρ v (fullShift k p (pairC k 21 a))
      rw [fullShift_ground,localProject_C]
      simp [pairC,hc]
    · intro a j hj
      change shiftLocal p v (specializeS ρ (originSlot k 21 a j)) =
        localProject ρ v (fullShift k p (originSlot k 21 a j))
      let i : Fin 22 := ⟨j,Nat.lt_succ_of_le hj⟩
      rw [fullShift_origin k p a i]
      change _ = (WittVector.map (localProject ρ v)
        (baseWitt k 21 p a + incWitt k 21 p a)).coeff i.val
      rw [map_add]
      cases a with
      | false =>
        rw [localProject_false,add_zero,WittVector.map_coeff,baseWitt,
          WittVector.coeff_mk,localProject_C]
        simp [originSlot,hc,i]
      | true =>
        rw [localProject_true,localProject_base,specializeS_slot ρ i,shiftLocal_X]
  have hg : shiftLocal p v (specializeS ρ g) = localProject ρ v (fullShift k p g) :=
    DFunLike.congr_fun he g
  rw [hg,localProject,RingHom.comp_apply,coeff_map,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,select_coeff]
  rfl

#print axioms local_shift_coeff

end
end Buchi.S10
