import InversePrefix
import InverseMask
import InverseCarry

open WittVector MvPolynomial
namespace Buchi.S7
noncomputable section

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
variable (T S : WittVector p R) (Y : Fin 5 → WittVector p R)
local notation "M" => MvPolynomial Slot R
local notation "W" => TruncatedWittVector p 22 M

def incFull (b : Bool) : W :=
  fullInc (flowLift T) (flowLift S) (flowLift ∘ Y) (flowEta p R) (flowXi p R) (flowLam p R) b

def incLin (b : Bool) : W :=
  linInc (flowLift T) (flowLift S) (flowLift ∘ Y) (flowEta p R) (flowXi p R) (flowLam p R) b

theorem flowPhi_eq (i : Slot) : flowPhi T S Y i = (incFull T S Y i.1).coeff i.2 := by
  rcases i with ⟨_|_,j⟩ <;> rfl

private theorem restrict_coeff {n : ℕ} (hn : n ≤ 22) {x y : W}
    (h : TruncatedWittVector.truncate hn x = TruncatedWittVector.truncate hn y)
    (j : Fin 22) (hj : j.val < n) : x.coeff j = y.coeff j := by
  have he := congrArg (fun z => z.coeff ⟨j.val,hj⟩) h
  rw [TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_truncate] at he
  exact he

private theorem mask_prefix {n : ℕ} (hn : n ≤ 22) (b : Bool) :
    let F := flowMap p (mask R n)
    let τ : W →+* TruncatedWittVector p n M := TruncatedWittVector.truncate hn
    τ (F (incFull T S Y b)) = τ (incFull T S Y b) ∧
    τ (F (incLin T S Y b)) = τ (incLin T S Y b) := by
  intro F τ
  have hl (x : WittVector p R) : F (flowLift x) = flowLift x := by
    apply TruncatedWittVector.ext
    intro j
    simp [F,flowMap_coeff,flowLift,mask]
  refine prefix_increments F τ _ _ _ _ _ _ b (hl T) (hl S) (fun j => hl (Y j)) ?_ ?_ ?_
  · apply TruncatedWittVector.ext
    intro j
    simp [F,τ,TruncatedWittVector.coeff_truncate,flowMap_coeff,flowEta,mask,j.isLt]
  · apply TruncatedWittVector.ext
    intro j
    by_cases hj : Fin.castLE hn j = 0 <;>
      simp [F,τ,TruncatedWittVector.coeff_truncate,flowMap_coeff,flowXi,mask,hj,j.isLt]
  · apply TruncatedWittVector.ext
    intro j
    have hz : 0 < n := Nat.zero_lt_of_lt j.isLt
    by_cases hj : Fin.castLE hn j = 0 <;>
      simp [F,τ,TruncatedWittVector.coeff_truncate,flowMap_coeff,flowLam,mask,pulse_coeff,hj,hz]

theorem flow_level (i : Slot) {a : Index} (ha : a ∈ (flowPhi T S Y i).support) :
    ∀ j ∈ a.support, j.2.val ≤ i.2.val := by
  have e := restrict_coeff (n := i.2.val+1) i.2.isLt (mask_prefix T S Y i.2.isLt i.1).1
    i.2 (Nat.lt_succ_self _)
  rw [flowMap_coeff, ← flowPhi_eq] at e
  exact fun j hj => Nat.le_of_lt_succ (mask_support e ha j hj)

/-- In the Witt addition linear + higher, the carry only contains slots
strictly below the output. This keeps mixed monomials involving an
output-level variable from leaking below twice the raw threshold. -/
theorem flow_carry (i : Slot) :
    let U := incFull T S Y i.1
    let L := incLin T S Y i.1
    let c := U.coeff i.2 - L.coeff i.2 - (U-L).coeff i.2
    mask R i.2.val c = c := by
  intro U L c
  let F := flowMap p (mask R i.2.val)
  have hn : i.2.val ≤ 22 := i.2.isLt.le
  let τ : W →+* TruncatedWittVector p i.2.val M := TruncatedWittVector.truncate hn
  obtain ⟨hU,hL⟩ := mask_prefix T S Y hn i.1
  have hd : τ (F (U-L)) = τ (U-L) := by rw [map_sub,map_sub,hU,hL,← map_sub]
  have e := carry_eq (F L) (F (U-L)) L (U-L) i.2
    (restrict_coeff hn hL) (restrict_coeff hn hd)
  rw [← map_add,add_sub_cancel] at e
  simp only [F,flowMap_coeff] at e
  simpa only [c,map_sub] using e

#print axioms flow_level
#print axioms flow_carry
end
end Buchi.S7
