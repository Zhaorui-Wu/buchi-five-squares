import FlowDiagonal
import SelectShift
import InverseNormalize

open WittVector Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section
variable {R L : Type} [CommRing R] [CommRing L] {p : ℕ} [Fact p.Prime]

/-- Change the coefficient ring on the first 22 slots. -/
def flowMap (p : ℕ) [Fact p.Prime] (f : R →+* L) :
    TruncatedWittVector p 22 R →+* TruncatedWittVector p 22 L :=
  (truncate 22).liftOfSurjective (truncate_surjective (p := p) (n := 22) (R := R))
    ⟨(truncate 22).comp (WittVector.map f),by
      intro x hx
      have hz : truncate 22 x = 0 := hx
      apply RingHom.mem_ker.mpr
      apply TruncatedWittVector.ext
      intro i
      rw [RingHom.comp_apply,coeff_truncate,WittVector.map_coeff,
        ← coeff_truncate (n := 22) x i,hz,TruncatedWittVector.coeff_zero,
        map_zero,TruncatedWittVector.coeff_zero]⟩

theorem flowMap_coeff (f : R →+* L) (a : TruncatedWittVector p 22 R) (i : Fin 22) :
    (flowMap p f a).coeff i = f (a.coeff i) := by
  obtain ⟨x,rfl⟩ := truncate_surjective (p := p) (n := 22) (R := R) a
  rw [flowMap,RingHom.liftOfSurjective_comp_apply]
  rfl

theorem pulse_coeff (p : ℕ) [Fact p.Prime] (x : R) (j i : Fin 22) :
    (flowPulse p j x).coeff i = if i = j then x else 0 := by
  rw [flowPulse,coeff_truncate]
  by_cases hij : i.val < j.val
  · rw [iterate_verschiebung_coeff_eq_zero _ hij,ite_eq_right (by omega : i ≠ j)]
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel (le_of_not_gt hij)]
  rw [iterate_verschiebung_coeff]
  by_cases he : i = j
  · simp [he,teichmuller_coeff_zero]
  rw [ite_eq_right he,teichmuller_coeff_pos _ _ _ (by omega)]

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
local notation "M" => MvPolynomial Slot R

def flowEta : TruncatedWittVector p 22 M :=
  TruncatedWittVector.mk p (fun j => MvPolynomial.X (false,j))

def flowXi : TruncatedWittVector p 22 M :=
  TruncatedWittVector.mk p (fun j => if j = 0 then 0 else MvPolynomial.X (true,j))

def flowLam : TruncatedWittVector p 22 M := flowPulse p 0 (MvPolynomial.X (true,0))

theorem axis_eta (b : Bool) (j : Fin 22) :
    flowMap p (axis R (b,j)) (flowEta p R) =
      if b then 0 else flowPulse p j X := by
  apply TruncatedWittVector.ext
  intro i
  cases b <;> simp [flowMap_coeff,flowEta,axis_X,pulse_coeff]

theorem axis_xi (b : Bool) (j : Fin 22) :
    flowMap p (axis R (b,j)) (flowXi p R) =
      if b ∧ j ≠ 0 then flowPulse p j X else 0 := by
  apply TruncatedWittVector.ext
  intro i
  cases b <;> by_cases h : j = 0 <;> by_cases g : i = 0 <;>
    simp [flowMap_coeff,flowXi,axis_X,pulse_coeff,h,g,Ne.symm]

theorem axis_lam (b : Bool) (j : Fin 22) :
    flowMap p (axis R (b,j)) (flowLam p R) =
      if b ∧ j = 0 then flowPulse p 0 X else 0 := by
  apply TruncatedWittVector.ext
  intro i
  cases b <;> by_cases h : j = 0 <;> by_cases g : i = 0 <;>
    simp [flowMap_coeff,flowLam,axis_X,pulse_coeff,h,g,Ne.symm]

#print axioms pulse_coeff
#print axioms axis_xi
end
end Buchi.S7
