import InverseRestore
import FirstNullRestore

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable (p : ℕ) (K : Type) [Field K] [Fact p.Prime] {ι κ : Type}
local notation "A" => idealMvPowerSeries K (fun _ : ι => 22)
local notation "E" => elimInr (fun _ : κ => 22)
local notation "B" => MvPolynomial E A
local notation "liftW" => flowMap p (C (σ := Slot) : B →+* MvPolynomial Slot B)
local notation "v₀" => (aevalIdentity p (fun _ : ι => 22) K)

private theorem recover_lift (z : ι) :
    flowMap p (C (σ := Slot)) (originalWitt p K z) = flowLift (v₀ z) := by
  apply TruncatedWittVector.ext
  intro j
  rw [flowMap_coeff]
  rfl

variable [CharP K p] (r : Fin 5 → ι) (d e : MarkData ι κ)
    (ρ : κ → MvPolynomial ι ℤ) (x y : ι)
local notation "Φ" => (C.comp (C.comp (C : K →+* A)) : K →+* MvPolynomial Slot B)

set_option maxHeartbeats 900000 in
/-- Restore both solved marks and all five roots before extracting
the actual translated row used in the charged family. -/
theorem restore_flowRow (hp : 21 < p) (hij : d.i ≠ e.i)
    (hd : d.Valid ρ x y r) (he : e.Valid ρ x y r)
    (g : MvPolynomial Slot K) (i : Index) :
    restoreErrors p K ρ ((shiftedPoint Φ
      (liftW (solvedT p K r d e)) (liftW (solvedS p K r d e))
      (liftW ∘ solvedY p K r d e) (flowXi p B) (flowEta p B) (flowLam p B) g).coeff i) =
      flowRow p K x y (labelPhi p K x y r) g i := by
  obtain ⟨ht,hs,hy⟩ := restore_pair p K r d e ρ x y hp hij hd he
  have hc : (restoreErrors p K ρ).comp (C.comp (C : K →+* A)) = C := by
    apply RingHom.ext
    intro a
    simp [restoreErrors]
  rw [restore_shiftedPoint hp,flowRow_shifted,hc,ht,hs]
  simp only [hy,recover_lift,Function.comp_def]

#print axioms restore_flowRow
end
end Buchi.S7
