import FlowMassScale
import FlowPayDer
import InverseSubstitute
import RawCost

open WittVector Polynomial Buchi.S9
open Arithmetic.WittCoordinateVanishing
open Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section
variable (p : ℕ) (k : Type) [Field k] [Fact p.Prime] {ι : Type}
local notation "E" => elimInr (fun _ : ι => 22)
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "M" => MvPolynomial Slot 𝒮
local notation "v₀" => (aevalIdentity p (fun _ : ι => 22) k)
local notation "T₀" => (flowLift ∘ v₀)
attribute [local irreducible] FlowPay FlowCredit

private theorem mass_inc (w : E → ℕ) :
    FlowCredit (massScale k p w) 2 (flowXi p 𝒮) ∧
    FlowCredit (massScale k p w) 6 (flowEta p 𝒮) ∧
    FlowCredit (massScale k p w) 6 (flowLam p 𝒮) := by
  refine ⟨mass_credit _ _ _ ?_,mass_credit _ _ _ ?_,mass_credit _ _ _ ?_⟩
  · intro j
    by_cases hj : j = 0
    · simp [flowXi,hj]
    · have h : j.val ≠ 0 := by omega
      simp [flowXi,hj,massScale_inc,cost,h]
  · intro j
    simp [flowEta,massScale_inc,cost,← Nat.mul_assoc]
  · intro j
    by_cases hj : j = 0 <;> simp [flowLam,pulse_coeff,hj,massScale_inc,cost]

private theorem mass_axis (q : ι → ℕ) (x : ι) :
    FlowPay (massScale k p (fun v : E => q v.1.1 * p^v.1.2)) (q x) (T₀ x) := by
  rw [FlowPay.iff]
  intro j
  simp only [Function.comp_apply,flowLift,coeff_truncate,WittVector.map_coeff,
    aevalIdentity,coeff_mk,dite_eq_left j.isLt]
  erw [massScale_label]
  exact mass_label le_rfl _

theorem flowRow_upper [CharP k p] (hp : 21 < p) (x y : ι) (r : Fin 5 → ι)
    (q : ι → ℕ) (hx : q x ≤ 2) (hy : q y ≤ 2) (hr : ∀ j, q (r j) ≤ 1)
    (f : MvPolynomial XY k) (hd : ExpCardCondition (baseWeight p) f (2*BuchiS8.A*p^21))
    (i : Index) (hi : 2*wt p i ≤ 6*Buchi.S10.a*p^21) (u : E →₀ ℕ)
    (hu : u ∈ (flowRow p k x y (labelPhi p k x y r) (MvPolynomial.rename slotEquiv f) i).support) :
    slotMass p q u ≤ (4*BuchiS8.A+6*Buchi.S10.a)*p^21 := by
  let w := fun v : E => q v.1.1 * p^v.1.2
  have ht := (mass_axis p k q x).mono hx
  have hs := (mass_axis p k q y).mono hy
  obtain ⟨hξ,hη,hl⟩ := mass_inc p k w
  have hs' := flowAt_pay hp ht hs (Y := T₀ ∘ r)
    (fun j => (mass_axis p k q (r j)).mono (hr j)) hξ
  have h₁ := (flowW_pay ht hs' 1).credit hη
  have h₀ := (flowW_pay ht hs' 0).credit hl
  have hc (a : k) : massScale k p w (MvPolynomial.C (MvPolynomial.C a)) ∈ flowCone M := by
    rw [massScale_C]
    exact flowCone_C _
  have hd' := flowPay_slot (ht.sub h₁) ((hs'.add h₁).add h₀)
    (MvPolynomial.C.comp (MvPolynomial.C : k →+* 𝒮)) hc _ _ (raw_reindex p f hd)
  rw [flowRow_shifted] at hu
  refine (massScale_bound p w _ _ hd' i u hu).trans ?_
  rw [Nat.add_mul,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.add_le_add le_rfl hi

#print axioms flowRow_upper
end
end Buchi.S7
