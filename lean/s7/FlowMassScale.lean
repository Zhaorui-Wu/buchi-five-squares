import FlowCone
import JointSlots
import Inverse

open Polynomial Buchi.S9
namespace Buchi.S7
noncomputable section
variable {k α : Type} [CommRing k]
local notation "B" => MvPolynomial α k
local notation "M" => MvPolynomial Slot B

/-- Record the label mass in the inner variable and twice the charge
    of the increments in the outer variable. -/
def massScale (k : Type) [CommRing k] (p : ℕ) (w : α → ℕ) :
    MvPolynomial Slot (MvPolynomial α k) →+*
      (MvPolynomial Slot (MvPolynomial α k))[X][X] :=
  (mapRingHom (slotScale (slotScale C w) (fun _ => 0))).comp
    (slotScale C (fun i : Slot => 2 * cost p i.1 i.2.val))

theorem massScale_label (p : ℕ) (w : α → ℕ) (i : α) :
    massScale k p w (MvPolynomial.C (MvPolynomial.X i)) =
      C (X ^ w i * C (MvPolynomial.C (MvPolynomial.X i))) := by
  simp [massScale,slotScale]

theorem massScale_inc (p : ℕ) (w : α → ℕ) (i : Slot) :
    massScale k p w (MvPolynomial.X i) =
      X ^ (2 * cost p i.1 i.2.val) * C (C (MvPolynomial.X i)) := by
  simp [massScale,slotScale]

theorem massScale_C (p : ℕ) (w : α → ℕ) (a : k) :
    massScale k p w (MvPolynomial.C (MvPolynomial.C a)) =
      C (C (MvPolynomial.C (MvPolynomial.C a))) := by
  simp [massScale,slotScale]

theorem massScale_bound (p : ℕ) (w : α → ℕ) (d : ℕ) (f : M)
    (h : X^d * massScale k p w f ∈ flowCone M)
    (i : Index) (u : α →₀ ℕ) (hu : u ∈ (f.coeff i).support) :
    Finsupp.weight w u ≤ d + 2*wt p i := by
  let c := fun v : Slot => 2 * cost p v.1 v.2.val
  have hc : Finsupp.weight c i = 2*wt p i := by
    rw [Finsupp.weight_eq_sum,wt,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold c
    rw [smul_eq_mul,Nat.mul_comm (i v),Nat.mul_assoc]
  rw [← hc,Nat.add_comm]
  have h₁ := h (Finsupp.weight c i + d)
  rw [coeff_X_pow_mul,massScale,RingHom.comp_apply,coe_mapRingHom,coeff_map] at h₁
  have h₂ := (slotScale_coeff_bound (slotScale C w) _ _ i _ h₁).trans (Nat.sub_le _ _)
  have he := slotScale_coeff C c f i (Finsupp.weight c i)
  rw [coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul] at he
  change (slotScale C w (((slotScale C c f).coeff (Finsupp.weight c i)).coeff i)).natDegree ≤ _ at h₂
  rw [he] at h₂
  by_contra! hlt
  have hz := coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hlt)
  have h₃ := slotScale_coeff C w (f.coeff i) u (Finsupp.weight w u)
  rw [hz,coeff_mul_C,coeff_X_pow,ite_eq_left rfl,one_mul] at h₃
  exact MvPolynomial.mem_support_iff.mp hu (by simpa using h₃.symm)

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem mass_credit (β : R →+* R[X][X]) (d : ℕ) (v : TruncatedWittVector p 22 R)
    (h : ∀ j : Fin 22, β (v.coeff j) = X^(d*p^j.val) * C (C (v.coeff j))) :
    FlowCredit β d v := by
  refine ⟨flowMap p (C.comp C) v,?_,?_⟩
  · rw [coneW_iff]
    intro j
    rw [flowMap_coeff,RingHom.comp_apply]
    exact flowCone_C _
  · apply TruncatedWittVector.ext
    intro j
    rw [flowMap_coeff,teich22_scale,flowMap_coeff,← pow_mul,RingHom.comp_apply,h]

theorem mass_label {a b : ℕ} (h : a ≤ b) (z : R) :
    X^b * C (X^a * C z) ∈ flowCone R := by
  intro n
  rw [coeff_mul_C,coeff_X_pow]
  split
  · next he =>
      rw [one_mul]
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      apply (natDegree_X_pow_le a).trans
      omega
  · simp

#print axioms massScale_bound
end
end Buchi.S7
