import InverseLabels
import FirstNullTranslate
import FlowToSeven

open MvPolynomial WittVector Buchi.S9 Buchi.S11
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k R : Type} [CommRing k] [CommRing R]
variable (T S : WittVector p R) (Y : Fin 5 → WittVector p R)
local notation "M" => MvPolynomial Slot R

/-- The outer shift uses Witt addition. Matching the first 22 slots
identifies it with the translated point of the finite flow. -/
theorem pairShift_at_flow (A : PairSlots k 21 →+* R) (α : k →+* R)
    (hc : ∀ c, A (pairC k 21 c) = α c)
    (hs : ∀ b (j : Fin 22), A (originSlot k 21 b j.val) = (if b then S else T).coeff j.val)
    (g : MvPolynomial Slot k) :
    eval₂Hom (C.comp A) (flowPhi T S Y) (pairShift k 21 p g) =
      shiftedPoint (C.comp α) (flowLift T) (flowLift S) (flowLift ∘ Y)
        (flowXi p R) (flowEta p R) (flowLam p R) g := by
  let ψ := eval₂Hom (C.comp A) (flowPhi T S Y)
  have hb (b : Bool) : truncate 22 (WittVector.map ψ (baseWitt k 21 p b)) =
      flowLift (if b then S else T) := by
    apply TruncatedWittVector.ext
    intro j
    rw [flowLift,coeff_truncate,coeff_truncate,WittVector.map_coeff,
      WittVector.map_coeff, baseWitt, coeff_mk]
    simp [ψ, hs b j]
  have hi (b : Bool) : truncate 22 (WittVector.map ψ (incWitt k 21 p b)) =
      incFull T S Y b := by
    apply TruncatedWittVector.ext
    intro j
    rw [coeff_truncate,WittVector.map_coeff,incWitt,coeff_mk,dite_eq_left j.isLt]
    exact (eval₂Hom_X' _ _ _).trans (flowPhi_eq T S Y (b,j))
  suffices h : ψ.comp (pairShift k 21 p) =
      shiftedPoint (C.comp α) (flowLift T) (flowLift S) (flowLift ∘ Y)
        (flowXi p R) (flowEta p R) (flowLam p R) from DFunLike.congr_fun h g
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [pairShift,ψ,shiftedPoint,slotPoint,hc]
  · rintro ⟨b,j⟩
    have he (v : WittVector p (JetSlots k 21)) :
        ψ (v.coeff j.val) = (truncate 22 (WittVector.map ψ v)).coeff j := rfl
    rw [RingHom.comp_apply,pairShift,eval₂Hom_X']
    erw [he (baseWitt k 21 p b + incWitt k 21 p b),map_add,map_add,hb,hi]
    cases b <;> simp [shiftedPoint,slotPoint,incFull,fullInc,add_sub_cancel]

section Labels

variable (p : ℕ) (k : Type) [Field k] [Fact p.Prime] {ι : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "v₀" => (aevalIdentity p (fun _ : ι => 22) k)
local notation "T₀" => (flowLift ∘ v₀)

/-- A coefficient in the §7 input to §11 is exactly a coefficient of the
translated point, keeping all five original root labels independent. -/
theorem flowRow_shifted (x y : ι) (r : Fin 5 → ι) (g : MvPolynomial Slot k) (i : Index) :
    flowRow p k x y (labelPhi p k x y r) g i =
      (shiftedPoint (C.comp (C : k →+* 𝒮)) (T₀ x) (T₀ y) (T₀ ∘ r)
        (flowXi p 𝒮) (flowEta p 𝒮) (flowLam p 𝒮) g).coeff i := by
  have hc (c : k) : labelMap k x y (pairC k 21 c) = C c := by
    simp [labelMap,pairC]
  have hs (b : Bool) (j : Fin 22) :
      labelMap k x y (originSlot k 21 b j.val) = (if b then v₀ y else v₀ x).coeff j.val := by
    rw [labelMap_slot k x y b j]
    cases b <;> simp [aevalIdentity]
  exact congrArg (fun z : MvPolynomial Slot 𝒮 => z.coeff i)
    (pairShift_at_flow (v₀ x) (v₀ y) (v₀ ∘ r) (labelMap k x y) C hc hs g)

#print axioms flowRow_shifted
end Labels
end
end Buchi.S7
