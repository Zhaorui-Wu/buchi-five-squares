import GeometricFrame
import MarkGermRegularRoots
import MakeMarkField

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

/-- The distinguished pole need not equal the place of the smooth
integer point. Both square-root steps are regular at the latter. -/
def LocalRadicals (v : D) (z : ℤ) (M : Mark AA D) (ι : D →+* LaurentSeries AA) : Prop :=
  M.q.valuationIdentity v < 0 ∧ AA⟮M.x,M.y⟯ = ⊤ ∧
  (∀ c : AA, ι (algebraMap AA D c) = HahnSeries.C c) ∧
  ι v = rationalGerm (PowerSeries.C (z:ℚ)+PowerSeries.X) ∧
  (∃ f g : PowerSeries AA, ι M.x = HahnSeries.ofPowerSeries ℤ AA f ∧
    ι M.y = HahnSeries.ofPowerSeries ℤ AA g) ∧
  (∃ y : PowerSeries AA, HahnSeries.ofPowerSeries ℤ AA (y^2) = ι M.first) ∧
  ∀ y : PowerSeries AA, HahnSeries.ofPowerSeries ℤ AA (y^2) = ι M.first →
    ∃ w : PowerSeries AA, w^2 = y - PowerSeries.C M.a

theorem PointedPlane.localRadicals (h : PointedPlane P x z u v) (hg : genusImpl AA D = 1) :
    ∃ (M : Mark AA D) (ι : D →+* LaurentSeries AA) (s : PowerSeries ℚ),
      ι u = rationalGerm s ∧ s.constantCoeff = x ∧ LocalRadicals v z M ι := by
  obtain ⟨q,hq⟩ := exists_projection_pole h.trans_v
  obtain ⟨M,rfl⟩ := existsMark hg q
  obtain ⟨ι,s,hι,hu,hs,hv⟩ := h.expansion
  have hv' : ι v = HahnSeries.ofPowerSeries ℤ AA
      (PowerSeries.map (algebraMap ℚ AA) (PowerSeries.C (z:ℚ)+PowerSeries.X)) := hv
  exact ⟨M,ι,s,hu,hs,hq,M.generates,hι,hv,M.rational_germ_xy ι hι hv hq,
    M.germ_first_root ι hι hv' hq,M.germ_second_root ι hι hv' hq⟩

#print axioms PointedPlane.localRadicals
end
end Buchi.S4
