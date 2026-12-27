import RootStages

open Module NumberField IntermediateField PowerSeries
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} {r w : PS} {l : ℝ}

theorem not_wild_of_steps [NumberField E] {S : Set E}
    (hs : IntermediateField.adjoin ℚ S = ⊤) (hl : 1 ≤ l)
    (hh : ∀ x ∈ S, absoluteLogHeight x ≤ (B:ℝ)^75*l)
    (hr : constantCoeff r ≠ 0) (hw : constantCoeff w ≠ 0)
    [NumberField E⟮constantCoeff r⟯]
    (h₁ : EvenQuadraticStep E E⟮constantCoeff r⟯ ((B:ℝ)^74*l))
    (h₂ : EvenQuadraticStep E⟮constantCoeff r⟯ E⟮constantCoeff r⟯⟮constantCoeff w⟯
      ((B:ℝ)^74*l)) : ¬ Wild E r w l := by
  unfold Wild
  rw [field_stages hr hw]
  rintro ⟨hf,hd,_,hbad⟩
  let : NumberField E⟮constantCoeff r⟯⟮constantCoeff w⟯ := hf
  exact hbad (SmallIntegralBasis.two_steps (K := E⟮constantCoeff r⟯⟮constantCoeff w⟯) hs hl hd hh h₁ h₂)

#print axioms not_wild_of_steps
end
end Buchi.S4
