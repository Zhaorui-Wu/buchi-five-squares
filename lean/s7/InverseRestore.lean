import InverseSubstitute
import InverseShiftMap

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
namespace Buchi.S7
noncomputable section

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime]
local notation "W" => TruncatedWittVector p 22 A

/-- Evaluation in the restored coefficient ring commutes with the
shift and extraction of each increment coefficient. -/
theorem restore_shiftedPoint [CharP A p] (hp : 21 < p) (φ : K →+* A) (ψ : A →+* B)
    (T S : W) (Y : Fin 5 → W) (g : MvPolynomial Slot K) (i : Index) :
    ψ ((shiftedPoint (C.comp φ) (flowMap p C T) (flowMap p C S) (flowMap p C ∘ Y)
      (flowXi p A) (flowEta p A) (flowLam p A) g).coeff i) =
    (shiftedPoint (C.comp (ψ.comp φ)) (flowMap p C (flowMap p ψ T)) (flowMap p C (flowMap p ψ S))
      (fun j => flowMap p C (flowMap p ψ (Y j))) (flowXi p B) (flowEta p B) (flowLam p B) g).coeff i := by
  have h (z : W) : flowMap p (map (σ := Slot) ψ) (flowMap p C z) =
      flowMap p C (flowMap p ψ z) := by
    apply TruncatedWittVector.ext
    intro j
    rw [flowMap_coeff,flowMap_coeff,map_C,flowMap_coeff,flowMap_coeff]
  have hc : (map (σ := Slot) ψ).comp (C.comp φ) = C.comp (ψ.comp φ) := by
    apply RingHom.ext
    intro x
    simp
  have hξ : flowMap p (map ψ) (flowXi p A) = flowXi p B := by
    apply TruncatedWittVector.ext
    intro j
    by_cases hj : j = 0 <;> simp [flowMap_coeff,flowXi,hj]
  have hη : flowMap p (map ψ) (flowEta p A) = flowEta p B := by
    apply TruncatedWittVector.ext
    intro j
    simp [flowMap_coeff,flowEta]
  have hl : flowMap p (map ψ) (flowLam p A) = flowLam p B := by
    apply TruncatedWittVector.ext
    intro j
    by_cases hj : j = 0 <;> simp [flowMap_coeff,flowLam,pulse_coeff,hj]
  have hy : flowMap p (map (σ := Slot) ψ) ∘ (flowMap p C ∘ Y) =
      (fun j => flowMap p C (flowMap p ψ (Y j))) := funext fun j => h (Y j)
  rw [← coeff_map,map_shiftedPoint hp,h,h,hξ,hη,hl,hc,hy]

#print axioms restore_shiftedPoint
end
end Buchi.S7
