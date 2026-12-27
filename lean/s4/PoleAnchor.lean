import PoleCharts
import PoleExceptional

/-! A pole chart over the bottom field suffices to choose the
distinguished pole and a field of definition of degree at most B. -/
open IntermediateField AlgebraicFunctionFields.V Module NumberField
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : MvPolynomial (Fin 2) ℤ} {x z : ℤ} {u v : D}

theorem PointedPlane.anchor (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hs : ChartSupply P u v) :
    ∃ (q : valuationSubringInProof AA D) (E : IntermediateField ℚ AA) (_ : NumberField E),
      q.valuationIdentity v < 0 ∧ finrank ℚ E ≤ B ∧ FixedPole E u v q := by
  obtain ⟨q,hq⟩ := h.exists_pole
  let E₀ : IntermediateField ℚ AA := ⊥
  let _ : NumberField E₀ := ⟨⟩
  have hd₀ : finrank ℚ E₀ ≤ B := by
    rw [show E₀ = ⊥ from rfl,IntermediateField.finrank_bot]
    decide
  obtain ⟨K,_,_,_,_,φ,hK⟩ := hs E₀ hd₀
  obtain ⟨b,ι,hι,hv,hu,ho⟩ := hK q (.inl hq)
  have hb : b.origin = none := by
    cases he : b.origin with
    | none => rfl
    | some α =>
      rw [he] at ho
      obtain ⟨_,ha,_⟩ := ho
      rw [shiftPole q hq] at ha
      omega
  have hx : (b.extend φ.toRingHom).abscissa = 1 := by
    simp [Row.abscissa,Row.extend,hb]
  have ht' : (b.extend φ.toRingHom).scale = PowerSeries.X^b.e := by
    simp [Row.scale,Row.extend,hb]
  rw [hx,map_one,ht'] at hv
  rw [ht'] at hu
  obtain ⟨E,hE,hdeg,hfix⟩ := h.poleField ht hd ι b.e hv _ hu
  exact ⟨q,E,hE,hq,hdeg,ι,hι,hfix⟩

#print axioms PointedPlane.anchor
end
end Buchi.S4
