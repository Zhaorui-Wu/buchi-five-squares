import SignedRows
import EquationBase
import LabelMap

open Polynomial Buchi.S9
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S11
noncomputable section

variable (p : ℕ) (k : Type) [Field k] {ι κ : Type}
local notation "𝒮" => idealMvPowerSeries k (fun _ : ι => 22)

theorem base_label (x : ι) : baseLabel p k x =
    MvPolynomial.X ⟨(x,0),Nat.zero_lt_succ 21⟩ ^ (p^21) :=
  grpOver_X p k x

theorem base_degree (x : ι) :
    (actualScale k ι p 21 (baseLabel p k x)).natDegree ≤ p^21 := by
  rw [base_label, map_pow, actualScale_X (K := k) (ι := ι) p 21 ⟨(x,0), Nat.zero_lt_succ 21⟩, natDegree_pow]
  refine (Nat.mul_le_mul_left _ (natDegree_mul_le.trans ?_)).trans (le_of_eq (Nat.mul_one _))
  simp

theorem base_cost [Fact p.Prime] (w : ι → ℝ) (x : ι) (hx : 0 ≤ w x) :
    actualCost p k 22 w (baseLabel p k x) = w x := by
  rw [base_label]
  exact actualCost_base p k 21 w (Fact.out : p.Prime).pos x hx

theorem base_eval [Fact p.Prime] (z : ι → ℤ) (x : ι) :
    ev k (fun _ : ι => 22) (wittVector_2 p k z) (baseLabel p k x) =
      (z x : k) ^ (p^21) := by
  rw [base_label, map_pow, ev]
  erw [MvPolynomial.aeval_X]
  change (WittVector.constantCoeff (p := p) (z x : WittVector p k)) ^ (p^21) = _
  rw [map_intCast]

theorem base_equation [Fact p.Prime] [CharP k p] (ρ : κ → MvPolynomial ι ℤ)
    (N : Submodule k 𝒮) {q : MvPolynomial ι ℤ} (hq : q ∈ Set.range ρ) :
    baseMap p k q ∈ scaledSpan (actualScale k ι p 21)
      (↑(PrimeRecursion.submoduleInProof_15 p k 22 primeK (labelledEquations p k ρ) ⊔ N) : Set 𝒮) 0 := by
  obtain ⟨j,rfl⟩ := hq
  refine AddSubmonoid.subset_closure ⟨baseMap p k (ρ j),?_,1,(one_mul _).symm,by simp⟩
  exact Submodule.mem_sup_left (equation_base p k ρ j)

#print axioms base_equation
end
end Buchi.S11
