import ParamPrimitiveRank

open IntermediateField Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {F : Binary} {l : ℝ} {x z : ℤ}

/-- Construct the integral triple at the degree of the original equation.
All coefficient bounds follow from the four projective estimates. -/
theorem poulakisPrimitive [submoduleInProof_4 KA E]
    (hl : 1 ≤ l) (hi : Irreducible (overKA F)) (hn : F.totalDegree ≤ B)
    (hc : coeffLogSup F ≤ l) (hinf : NoRationalInfinity F)
    (he : MvPolynomial.eval ![x,z] F = 0) (hz : z ≠ 0)
    (ht : Transcendental KA t) (hv : Transcendental KA (v 0))
    (hf : MvPolynomial.aeval v (overKA F) = 0)
    (hgen : KA⟮v 0,v 1⟯ = ⊤) (htop : KA⟮t⟯ = ⊤)
    (hp : PoulakisCoordinate l t (v 0)) (hq : PoulakisCoordinate l t (v 1)) :
    ∃ W U V : Binary, PrimitiveMap W U V t v ∧ W.IsHomogeneous F.totalDegree ∧
      U.IsHomogeneous F.totalDegree ∧ V.IsHomogeneous F.totalDegree ∧
      GeometricPoles F W U V ∧ coeffLogSup W ≤ (B:ℝ)^47*l ∧
      coeffLogSup U ≤ (B:ℝ)^47*l ∧ coeffLogSup V ≤ (B:ℝ)^47*l := by
  obtain ⟨_,_,_,hx,hy,hb,hg⟩ := normalizedGraph ht hv hf hp hq
  obtain ⟨W,U,V,h,hW,hU,hV,ho⟩ := hg.exactDegree hi hinf hgen htop
  exact ⟨W,U,V,h,hW,hU,hV,ho,parameterHeights hl hi hn hc hinf he hz hx hy hb hg
    (h.cleared hg) hW hU hV⟩

#print axioms poulakisPrimitive
end Buchi.S3.Param
