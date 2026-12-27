import SolvedCoeff
import InverseRestorePair
import FreeSquareBridge

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial WittVector Buchi.S6 Buchi.S9 Buchi.S11
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}
    (ρ : κ → MvPolynomial ι ℤ) (r : Fin 5 → ι) (d e : MarkData ι κ)
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B

def solvedScale : B →+* Polynomial B :=
  slotScale (actualScale K ι p 21) (fun v : E => p^v.1.2)

theorem pair_contact [CharP K p] {x y : ι} (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.Valid ρ x y r) (he : e.Valid ρ x y r)
    (f : MvPolynomial XY K) (i : Index)
    (hs : ∀ j, X baseG ^ squareOrder p ∣ squareChange K p j f)
    (hb : ((solvedScale (ι := ι) (κ := κ) p K)
      (solvedCoeff p K r d e (rename slotEquiv f) i)).natDegree ≤ 20*BuchiS8.A*p^21) :
    PairContact p K ρ (flowRow p K x y (labelPhi p K x y r) (rename slotEquiv f) i)
      d.g e.g (squareOrder p) := by
  have hf := fun j => freeSquare_of_squareChange hp (hs j)
  obtain ⟨h₁,h₂⟩ := solved_pair p K r d e hp hij hd.1 he.1
  exact pair_of_free hf hp _ _ _ _ _ _ _ (by simp [flowXi]) d.g e.g h₁ h₂ i ρ _
    (restore_flowRow p K r d e ρ x y hp hij hd he _ _) hb
    (solved_quadratic p K ρ r d e hp hij hd he _ _)

#print axioms pair_contact
end
end Buchi.S7
