import ParamPoleRank
import ParamPoleRat
import ParamPoleCost
import ParamIntegerKernel
import LocalMain

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}
  {E : IntermediateField ℚ AA}
  {K I : Type} [Field K] [Algebra E K] [Fintype I]
  {q : valuationSubringInProof AA D}
open scoped Classical

open Buchi.S3.Param
local notation "Q₀" => (⊥ : IntermediateField ℚ AA)

theorem PointedPlane.representativesOfIntegral [Algebra ℚ D] [IsScalarTower ℚ AA D] {t : D}
    (h : PointedPlane P x z u v) (ht : P.degreeOf 0 = P.totalDegree)
    (hd : P.totalDegree ≤ B) (hl : 1 + coeffLogSup P ≤ l)
    (htr : Transcendental AA t) (htop : AA⟮t⟯ = ⊤) (hu : u ∈ ℚ⟮t⟯) (hv : v ∈ ℚ⟮t⟯)
    [Algebra Q₀ K]
    (b : I → Row K) (φ : K →ₐ[Q₀] AA) (hb : CompleteRows P u v φ b)
    (W : Fin (P.degreeOf 0+1) → Col (P.degreeOf 0) → ℤ)
    (hi : LinearIndependent ℚ (fun i j => (W i j : ℚ)))
    (hk : ∀ i, (system (P.degreeOf 0) (4*B^2+8) (below b)).mulVec (fun j => (W i j : K)) = 0)
    (hw : ∀ i j, |(W i j : ℝ)| ≤ Real.exp ((B:ℝ)^18*l)) :
    Representatives u v t l := by
  obtain ⟨c,hc,hs⟩ := h.rationalPoleSections ht htr htop hu hv b φ hb
  obtain ⟨hl',hA,_⟩ := planeHeight P hl
  have hn := ht.le.trans hd
  refine ⟨P.degreeOf 0,fun i => polePoly (planeA P) (W i),c,(h.power ht).2.1,hn,hc,
    polePoly_independent h ht hi,fun i => hs (W i) (hk i),
    fun i => polePoly_degree hn _ _,fun i => ?_⟩
  exact polePoly_mass hn hl' hA _ le_rfl (hw i)

theorem higherSections_of_finite (hj : FiniteEisenstein) : HigherSections := by
  intro D _ _ _ _ _ P x z u v l h hg ho _ hd hl t htr htop hu hv
  have ht := ho.noRational.degreeZero
  let _ : NumberField Q₀ := ⟨⟩
  have hd₀ : finrank ℚ Q₀ ≤ B := by rw [IntermediateField.finrank_bot]; decide
  obtain ⟨K,I,_,_,_,_,_,b,φ,hc,hb,hr⟩ := h.completeRows ht hd hl hj Q₀ hd₀
  obtain ⟨W,hi,hk,hw⟩ := integerKernel b (ht.le.trans hd) (planeHeight P hl).1 hc hb
    (h.poles_rank ht hd hg b φ hr)
  exact h.representativesOfIntegral ht hd hl htr htop hu hv b φ hr W hi hk hw

#print axioms higherSections_of_finite
end
end Buchi.S4
