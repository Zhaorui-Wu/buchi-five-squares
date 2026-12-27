import PointedMark
import TraceFromRRHeight

open Module Polynomial MordellPlaneCurves.AbcStatement
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4.Window.NF
noncomputable section
local notation "AA" => AlgebraicNumbers

/-- The absolute height is unchanged by any choice of the image field.
    Use the embedding itself to give the target its source-algebra structure. -/
theorem height_equiv {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (φ : E ≃ₐ[ℚ] K) (x : E) : absoluteLogHeight (φ x) = absoluteLogHeight x := by
  let _ := φ.toRingEquiv.toRingHom.toAlgebra
  exact RR.heightTransfer (K := K) x

theorem Small.transport (σ : AA ≃ₐ[ℚ] AA) {z : AA} {n : ℕ} {Y : ℝ}
    (hz : Small z n Y) : Small (σ z) n Y := by
  obtain ⟨E,_,x,rfl,hE,hx⟩ := hz
  let φ := E.equivMap σ.toAlgHom
  let _ : NumberField (E.map σ.toAlgHom) := {}
  exact ⟨E.map σ.toAlgHom,inferInstance,φ x,rfl,φ.toLinearEquiv.finrank_eq.symm.trans_le hE,
    (height_equiv φ x).trans_le hx⟩

theorem NumeratorData.transport {E K : IntermediateField ℚ AA} [NumberField E] [NumberField K]
    (φ : E ≃ₐ[ℚ] K) {n : ℕ} {N : Fin n → Polynomial E} {l : ℝ}
    (hN : NumeratorData N l) :
    NumeratorData (fun i => (N i).map φ.toRingEquiv.toRingHom) l := by
  refine ⟨fun i => natDegree_map_le.trans (hN.1 i), fun i j hj => ?_⟩
  rw [coeff_map]
  exact (height_equiv φ _).trans_le (hN.2 i j hj)

#print axioms Small.transport
#print axioms NumeratorData.transport
end
end Buchi.S4.Window.NF
