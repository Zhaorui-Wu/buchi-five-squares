import InverseActual
import RawClearing

open Polynomial Buchi.S11
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable (p : ℕ) (k : Type) [Field k] [Fact p.Prime] {ι : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)
local notation "v₀" => (aevalIdentity p (fun _ : ι => 22) k)
local notation "σ₀" => (actualScale k ι p 21)

/-- The two base labels and five root labels feed the actual map. -/
def labelPhi (x y : ι) (r : Fin 5 → ι) : Slot → MvPolynomial Slot 𝒮 :=
  flowPhi (v₀ x) (v₀ y) (v₀ ∘ r)

omit [Fact p.Prime] in
theorem label_vector_degree (x : ι) (j : ℕ) (hj : j ≤ 21) :
    (σ₀ ((v₀ x).coeff j)).natDegree ≤ p^j := by
  have hj' := Nat.lt_succ_of_le hj
  rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hj',
    actualScale_X (K := k) (ι := ι) p 21 ⟨(x,j),hj'⟩]
  exact natDegree_mul_le.trans (by simp)

theorem labelPhi_forward [CharP k p] (x y : ι) (r : Fin 5 → ι) (hp : 21 < p) :
    Forward p σ₀ (rawDen k x y r) (labelPhi p k x y r) := by
  have hz (z : ι) : (v₀ z).coeff 0 = rootSlot k z := by
    rw [aevalIdentity,WittVector.coeff_mk,dite_eq_left (Nat.zero_lt_succ 21)]
    rfl
  have h := flowPhi_forward (v₀ x) (v₀ y) (v₀ ∘ r) hp σ₀
    (label_vector_degree p k x) (label_vector_degree p k y)
    (fun i => label_vector_degree p k (r i))
  simpa only [Function.comp_apply,hz,rawDen,labelPhi] using h

#print axioms labelPhi_forward
end
end Buchi.S7
