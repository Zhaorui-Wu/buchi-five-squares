import PoleShift
import PoleGaloisRow
import PoleLiftAuto
import PoleConjugate
import PoleClosed
import PoleExceptional

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA} [NumberField E]
  {K I : Type} [Field K] [NumberField K] [Algebra E K] [IsGalois E K] [Fintype I]
  {q : valuationSubringInProof AA D}


def FixedPole (E : IntermediateField ℚ AA) (u v : D) (q : valuationSubringInProof AA D) : Prop :=
  ∃ ι : D →ₐ[AA] LaurentSeries AA, (∀ a ≠ 0, (ι a).order = q.valuationIdentity a) ∧
    ∀ σ : AA ≃ₐ[ℚ] AA, σ ∈ E.fixingSubgroup →
      conjugate σ (ι u) = ι u ∧ conjugate σ (ι v) = ι v

omit [IsGalois E K] [NumberField K] [NumberField E] in
theorem FixedPole.realized (h : PointedPlane P x z u v) (hf : FixedPole E u v q)
    {b : Row K} {φ : K →ₐ[E] AA} {n r : ℕ} {Δ : Polynomial E}
    (hb : b.Realized φ v ((planeA P:D)*u) q r m n Δ) (σ : K ≃ₐ[E] K) :
    (b.conj σ).Realized φ v ((planeA P:D)*u) q r m n Δ := by
  classical
  obtain ⟨e,he⟩ := h.chart
  obtain ⟨ιq,hq,hfix⟩ := hf
  obtain ⟨τ,hτ,hmap⟩ := poleLiftAuto φ σ
  obtain ⟨hu,hw⟩ := hfix τ hτ
  obtain ⟨p,ι,hv,hx,hy,ho⟩ := hb
  obtain ⟨p',ι',hv',hm,heq⟩ := he.exists_poleConj_fixed h τ p ι hv q ιq hq hu hw
  refine ⟨p',ι',hv',?_,?_,?_⟩
  · rw [b.conj_abscissa φ σ τ hmap,b.conj_scale φ σ τ hmap,hx,map_mul,← hm,he.conjD_v]
  · rw [b.conj_ordinate φ σ τ hmap,b.conj_scale φ σ τ hmap,hy,map_mul,← hm,
      map_mul,map_intCast,he.conjD_u]
  · rw [b.conj_threshold,if_congr heq rfl rfl]
    exact ho

#print axioms FixedPole.realized
end
end Buchi.S4
