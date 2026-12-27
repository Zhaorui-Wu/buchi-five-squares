import ParamHigher
import ParamEntry

/-! Complete genus-zero sections, using only the individual coefficient
bounds for the algebraic jets. There is no genus-zero parametrization,
effectivity, height or Galois-descent hypothesis left to supply. -/
open IntermediateField Module MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
local notation "Q₀" => (⊥ : IntermediateField ℚ AlgebraicNumbers)

theorem higherSections : HigherSections := by
  intro D _ _ _ _ _ P x z u v l h hg ho _ hd hl t htr htop hu hv
  have ht := ho.noRational.degreeZero
  let _ : NumberField Q₀ := ⟨⟩
  have hd₀ : finrank ℚ Q₀ ≤ B := by rw [IntermediateField.finrank_bot]; decide
  obtain ⟨K,I,_,_,_,_,_,b,φ,hc,hb,hr⟩ := h.completeEntryRows ht hd hl Q₀ hd₀
  obtain ⟨W,hi,hk,hw⟩ := Sharp.integerKernel b (ht.le.trans hd) (planeHeight P hl).1 hc hb
    (h.poles_rank ht hd hg b φ hr)
  exact h.representativesOfIntegral ht hd hl htr htop hu hv b φ hr W hi hk hw

#print axioms higherSections
end Buchi.S4
