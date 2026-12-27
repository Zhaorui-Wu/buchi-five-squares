import ParamChart
import ParamScaleKernel

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S3

theorem rational_expression {r a : D} (e : D →ₐ[AA] LaurentSeries AA)
    (hr : Transcendental AA (e r)) (ha : e a ∈ AA⟮e r⟯)
    (hs : ∀ σ : AA ≃ₐ[ℚ] AA, conjugate σ (e r) = e r ∧ conjugate σ (e a) = e a) :
    ∃ p q : Polynomial ℚ, q ≠ 0 ∧ a * Polynomial.aeval r (q.map (algebraMap ℚ AA)) =
      Polynomial.aeval r (p.map (algebraMap ℚ AA)) ∧ IsCoprime p q := by
  let : CharZero (LaurentSeries AA) := charZero_of_injective_algebraMap (algebraMap AA (LaurentSeries AA)).injective
  obtain ⟨p,q,hq,h,hc⟩ := Param.rat_fixed_graph hr ha
    (fun σ => ⟨conjugate σ,conjugate_const σ,hs σ⟩)
  have hcst : (algebraMap AA (LaurentSeries AA)).comp (algebraMap ℚ AA) =
      algebraMap ℚ (LaurentSeries AA) := Subsingleton.elim _ _
  refine ⟨p,q,hq,?_,hc⟩
  apply e.injective
  change e (a * Polynomial.aeval r (q.map (algebraMap ℚ AA))) =
    e (Polynomial.aeval r (p.map (algebraMap ℚ AA)))
  rw [map_mul,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_eq_aeval_map hcst,← Polynomial.aeval_eq_aeval_map hcst]
  exact h

def RationalCoordinate (r a : D) : Prop :=
  ∃ p q : Polynomial ℚ, q ≠ 0 ∧ a * Polynomial.aeval r (q.map (algebraMap ℚ AA)) =
      Polynomial.aeval r (p.map (algebraMap ℚ AA)) ∧ IsCoprime p q

theorem PointedPlane.rationalChart (h : PointedPlane P x z u v) (hg : genusImpl AA D = 0) :
    ∃ (e : D →ₐ[AA] LaurentSeries AA) (r : D), PhysicalChart x z u v e ∧
      AA⟮r⟯ = ⊤ ∧ Transcendental AA r ∧ (e r).order = -1 ∧
      RationalCoordinate r u ∧ RationalCoordinate r v := by
  obtain ⟨e,he⟩ := h.chart
  obtain ⟨r,ht,ho,hc,hc',hgen⟩ := h.normalized he hg
  have hr : Transcendental AA (e r) := by
    apply transcendentalIffRange.mpr
    rintro ⟨c,heq⟩
    rw [← heq,LaurentSeries.algebraMap_apply] at hc
    norm_num [HahnSeries.C,HahnSeries.coeff_single] at hc
  have ht' : Transcendental AA r := by
    apply transcendentalIffRange.mpr
    rintro ⟨c,hc⟩
    exact transcendentalIffRange.mp hr ⟨c, by rw [← hc,e.commutes]⟩
  obtain ⟨s,hs,_⟩ := he.1
  have hv := he.2
  have hu' (σ : AA ≃ₐ[ℚ] AA) : conjugate σ (e u) = e u := by
    rw [hs]; exact conjugate_germ σ s
  have hv' (σ : AA ≃ₐ[ℚ] AA) : conjugate σ (e v) = e v := by
    rw [hv]; exact conjugate_germ σ (PowerSeries.C (z:ℚ)+PowerSeries.X)
  have hh (σ : AA ≃ₐ[ℚ] AA) :=
    param_invariant hgen ho hc hc' σ (hu' σ) (hv' σ)
  refine ⟨e,r,he,ht,ht',ho,rational_expression e hr ?_ (fun σ => ⟨hh σ,hu' σ⟩),
    rational_expression e hr ?_ (fun σ => ⟨hh σ,hv' σ⟩)⟩ <;>
    rw [hgen] <;> exact subset_adjoin AA _ (by simp)

#print axioms PointedPlane.rationalChart
end
end Buchi.S4
