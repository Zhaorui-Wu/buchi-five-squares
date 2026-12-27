import FlowPulse

open WittVector Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

def flowLift (v : WittVector p R) : TruncatedWittVector p 22 (MvPolynomial Slot R) :=
  truncate 22 (WittVector.map MvPolynomial.C v)

variable (T S : WittVector p R) (Y : Fin 5 → WittVector p R)

/-- Two ordered Witt increments over the full ring of independent slots. -/
def flowPhi (i : Slot) : MvPolynomial Slot R :=
  let v := flowLift T
  let w := flowLift S
  let y := flowLift ∘ Y
  if i.1 then (flowV v w y (flowEta p R) (flowXi p R) (flowLam p R)).coeff i.2
  else (flowU v w y (flowEta p R) (flowXi p R)).coeff i.2

local notation "T₀" => (T.coeff 0)
local notation "S₀" => (S.coeff 0)
local notation "Y₀" => (fun j => WittVector.coeff (Y j) 0)

private theorem axis_W_base (i : Slot) (j : Fin 5) :
    base22 p R[X] (flowMap p (axis R i) (flowW (flowLift T) (flowLift S) j)) =
      C (flowW T₀ S₀ j) := by
  rw [flowW_map,flowW_map,flowW_map]
  have he (v : WittVector p R) : base22 p R[X] (flowMap p (axis R i) (flowLift v)) =
      C (v.coeff 0) := by
    change (flowMap p (axis R i) (flowLift v)).coeff 0 = _
    rw [flowMap_coeff,flowLift,coeff_truncate,WittVector.map_coeff,axis_C]
    rfl
  rw [he,he]

private theorem axis_B_base (i : Slot) :
    base22 p R[X] (flowMap p (axis R i) (flowB (flowLift ∘ Y))) = C (flowB Y₀) := by
  rw [flowB_map,flowB_map,flowB_map]
  congr 1
  funext j
  change (flowMap p (axis R i) (flowLift (Y j))).coeff 0 = _
  rw [flowMap_coeff,flowLift,coeff_truncate,WittVector.map_coeff,axis_C]
  rfl

variable [CharP R p]

/-- Restrict the actual increment polynomials to one independent variable.
    The answer is exactly linear at the matching output slot. -/
theorem axis_flowPhi (i : Slot) :
    axis R i (flowPhi T S Y i) =
      C (if i.1 then (if i.2.val = 0 then flowW T₀ S₀ 0 else flowB Y₀) ^ rawWt p i
        else -(flowW T₀ S₀ 1 ^ rawWt p i)) * X := by
  obtain ⟨a,b,c,hU,hV⟩ := flow_tangent (flowLift T) (flowLift S) (flowLift ∘ Y)
    (flowXi p R) (flowEta p R) (flowLam p R)
  rcases i with ⟨_|_,j⟩
  · simp only [flowPhi,Bool.false_eq_true,ite_false,flowU,hU,← flowMap_coeff (p := p)]
    rw [map_sub,map_mul,map_neg,map_mul,map_mul,axis_xi,axis_eta]
    simp only [Bool.false_eq_true,false_and,ite_false,zero_mul,sub_zero]
    rw [pulse_mul,map_neg,axis_W_base,← iterateFrobenius_def,map_neg,iterateFrobenius_def,
      map_neg,map_pow]
    rfl
  · simp only [flowPhi,ite_true,flowV,hV,← flowMap_coeff (p := p)]
    simp only [map_add,map_mul,map_pow]
    rw [axis_eta,axis_xi,axis_lam]
    simp only [true_and,ite_true,mul_zero,zero_mul,zero_add,add_zero]
    by_cases hj : j = 0
    · subst j
      simp [pulse_mul,axis_W_base,rawWt]
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [ite_eq_left (show j ≠ 0 from hj)]
      simp only [hj,ite_false,mul_zero,zero_mul,zero_add,add_zero,hj']
      let t := flowPulse p j (X : R[X])
      rw [show ∀ z u : TruncatedWittVector p 22 R[X],
          z*t + t^2*u = (z+t*u)*t by intros; ring,
        pulse_mul,map_add,axis_B_base,map_mul,pulse_base j hj,zero_mul,add_zero]
      rfl

theorem flowPhi_diag (i : Slot) :
    (flowPhi T S Y i).coeff (unitSlot i) =
      if i.1 then (if i.2.val = 0 then flowW T₀ S₀ 0 else flowB Y₀) ^ rawWt p i
        else -(flowW T₀ S₀ 1 ^ rawWt p i) := by
  rw [unitSlot,← axis_coeff,axis_flowPhi,coeff_C_mul,coeff_X_one,mul_one]

theorem flowPhi_diag_ne_zero [IsDomain R]
    (hm : ∀ j, flowMark T₀ S₀ j ≠ 0) (hy : ∀ j, (Y j).coeff 0 ≠ 0) (i : Slot) :
    (flowPhi T S Y i).coeff (unitSlot i) ≠ 0 := by
  rw [flowPhi_diag]
  split
  · apply pow_ne_zero
    split
    · exact flowW_ne_zero _ _ hm _
    · exact flowB_ne_zero _ hy
  · exact neg_ne_zero.mpr (pow_ne_zero _ (flowW_ne_zero _ _ hm _))

#print axioms flowPhi_diag
#print axioms flowPhi_diag_ne_zero
end
end Buchi.S7
