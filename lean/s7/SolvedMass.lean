import PairDischarge
import FirstNullSolveDegree
import FlowSpecialize
import FlowMass

open MvPolynomial WittVector Buchi.S9 Buchi.S11
open Arithmetic.WittCoordinateVanishing Arithmetic.WittCoordinateVanishing.Buchi06
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable (p : ℕ) (K : Type) [Field K] [Fact p.Prime] {ι κ : Type}
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A

variable (r : Fin 5 → ι) (d e : MarkData ι κ)
local notation "L" => FormalAxes
local notation "D" => idealMvPowerSeries K (fun _ : L => 22)
local notation "η" => (C.comp (C : K →+* A) : K →+* B)
local notation "v₀" => (aevalIdentity p (fun _ : L => 22) K)

def jointAxes : L → TruncatedWittVector p 22 B
  | none => solvedT p K r d e
  | some none => solvedS p K r d e
  | some (some j) => solvedY p K r d e j

private theorem lift_axis (z : L) :
    flowLift (v₀ z) = flowMap p (C (σ := Slot)) (truncate 22 (v₀ z)) := by
  apply TruncatedWittVector.ext
  intro j
  rw [flowMap_coeff]
  rfl

local notation "ψ" => (specializeFlow p η (jointAxes p K r d e))

variable [CharP K p]
def jointRoot (i : Fin 5) : L := some (some i)

theorem specialize_row (hp : 21 < p) (g : MvPolynomial Slot K) (i : Index) :
    ψ (flowRow p K (none : L) (some none) (labelPhi p K none (some none) jointRoot) g i) =
    solvedCoeff p K r d e g i := by
  have hc : (ψ).comp (C : K →+* D) = η := by
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,specializeFlow,eval₂Hom_C]
  rw [flowRow_shifted]
  have hy : (flowLift ∘ v₀) ∘ jointRoot =
      (flowMap p (C (σ := Slot))) ∘ (fun j => truncate 22 (v₀ (jointRoot j))) :=
    funext fun j => lift_axis p K (jointRoot j)
  rw [hy,Function.comp_apply,Function.comp_apply,lift_axis,lift_axis,restore_shiftedPoint hp,hc]
  simp only [specialize_axis]
  rfl

theorem solved_cap (hp : 21 < p) (hij : d.i ≠ e.i) (f : MvPolynomial XY K)
    (hd : ExpCardCondition (baseWeight p) f (2*BuchiS8.A*p^21))
    (i : Index) (hi : 2*wt p i ≤ 6*Buchi.S10.a*p^21) :
    ((solvedScale (ι := ι) (κ := κ) p K)
      (solvedCoeff p K r d e (rename slotEquiv f) i)).natDegree ≤ 20*BuchiS8.A*p^21 := by
  obtain ⟨ht,hs,hy⟩ := solved_degree p K r d e hp hij
  let σ := solvedScale (ι := ι) (κ := κ) p K
  have hz (l : L) : FlowDeg σ (2*axisPrice l) (jointAxes p K r d e l) := by
    rcases l with _|(_|j)
    · exact ht
    · exact hs
    · exact hy j
  have hc (c : K) : (σ (η c)).natDegree ≤ 0 := by
    simp [σ,solvedScale,slotScale,actualScale]
  rw [← specialize_row p K r d e hp]
  have hh := flowRow_upper p K hp (none : L) (some none) jointRoot axisPrice le_rfl le_rfl
    (fun _ => le_rfl) f hd i hi
  refine (specialize_degree p η _ σ hc hz _ _ hh).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

#print axioms solved_cap
end
end Buchi.S7
