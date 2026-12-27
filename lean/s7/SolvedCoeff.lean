import ErrorLocal
import InverseRestore

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial WittVector
namespace Buchi.S7
noncomputable section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}
    (ρ : κ → MvPolynomial ι ℤ) (r : Fin 5 → ι) (d e : MarkData ι κ)
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "W" => TruncatedWittVector p 22 B
local notation "Q" => (quadSet ρ)
local notation "ψ" => (keepErrors A Q)
local notation "ω" => (flowMap p ψ)

local notation "liftW" => flowMap p (C (σ := Slot) : B →+* MvPolynomial Slot B)
local notation "Φ" => (C.comp (C.comp (C : K →+* A)) : K →+* MvPolynomial Slot B)

def solvedCoeff (g : MvPolynomial Slot K) (i : Index) : B :=
  (shiftedPoint Φ (liftW (solvedT p K r d e)) (liftW (solvedS p K r d e))
    (liftW ∘ solvedY p K r d e) (flowXi p B) (flowEta p B) (flowLam p B) g).coeff i

theorem solved_quadratic [CharP K p] {x y : ι} (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.Valid ρ x y r) (he : e.Valid ρ x y r)
    (g : MvPolynomial Slot K) (i : Index) :
    ∀ v ∈ (solvedCoeff p K r d e g i).vars, (ρ v.1.1).totalDegree ≤ 2 := by
  obtain ⟨ht,hs,hy⟩ := kept_solution p K ρ r d e hp hij hd he
  have hc : (ψ).comp (C.comp (C : K →+* A)) = C.comp (C : K →+* A) := by
    ext c
    simp
  suffices hx : ψ (solvedCoeff p K r d e g i) = solvedCoeff p K r d e g i from
    fun v hv => fixed_vars A Q _ hx hv
  rw [solvedCoeff,restore_shiftedPoint hp,hc,ht,hs]
  simp only [hy,Function.comp_def]

#print axioms solved_quadratic
end
end Buchi.S7
