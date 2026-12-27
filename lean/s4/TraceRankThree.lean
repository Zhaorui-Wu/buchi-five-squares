import TraceRankThreePlane

open IntermediateField AlgebraicFunctionFields.V Module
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

/-- Choose a small numerator for a triple pole, excluding the plane
of constants and the previously chosen double-pole section. -/
theorem PointedPlane.pureThreeOfRealized (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hq : q.valuationIdentity v < 0)
    (hL : 1 + coeffLogSup P ≤ l)
    (N₂ : Fin (P.degreeOf 0) → Polynomial E)
    (hpole₂ : PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N₂))
    (b : I → Row K) (hm : m = 4*B^2+8) (hs : Closed E b)
    (he : ∀ i, 0 < (b i).e ∧ (b i).e ≤ B)
    (hα : ∀ i c, (b i).origin = some c →
      Polynomial.aeval c (planeGram (scaledOver E (planeA P) (planeQ P))).det = 0)
    (φ : K →ₐ[E] AA)
    (hb : ∀ i, (b i).Realized φ v ((planeA P:D)*u) q 3 m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det)
    (hc : Covers b φ v ((planeA P:D)*u) q 3 m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det)
    (hpu : ∀ i, (b i).Puiseux (scaledOver E (planeA P) (planeQ P))) :
    ∃ N : Fin (P.degreeOf 0) → Polynomial E, NumeratorData N l ∧
      PurePole q 3 (sectionValue (planeA P) (planeQ P) v u N) := by
  let Δ := (planeGram (scaledOver E (planeA P) (planeQ P))).det
  let z₀ := constantVector K m (P.degreeOf 0) Δ
  have hdim := h.branch_rank htop hd hg hq (r := 3) (by decide) (by decide) hm b φ hb
  let W := Submodule.span K {coeffVector K m N₂,z₀}
  have hdimW : finrank K W ≤ 2 := span_pair_dimension _ _
  obtain ⟨_,hn,_,w,hw⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  obtain ⟨hl,hA,hcoeff⟩ := planeHeight P hL
  have hdeg := planeQ_degree P htop
  obtain ⟨N,hN,hdiv,hout⟩ := choosePlaneNumerator (planeQ P) (htop.trans_le hd) hn hl
    hdeg hA hcoeff w hw hev hy b hm hs he hα (fun i => (hb i).cut) hpu W
    (lt_of_le_of_lt hdimW (lt_of_lt_of_le (by decide : 2 < 3) hdim))
  have hEq := sectionSpec (planeQ P) N hn w hw hev hy
  have hEq₂ := sectionSpec (planeQ P) N₂ hn w hw hev hy
  have hout' := section_not_affine h.trans_v hn w hw φ Δ N₂ N hEq₂ hEq hout
  have hy' := monicPoles _ (scaledDegrees (A := planeA P) _ hdeg) (scaledRelation _ hn hy)
  have hδ := gramEvalNe (E := E) (planeQ P) hn w hw hev hy
  refine ⟨N,hN,pure_three hg hpole₂ ?_ hout'⟩
  exact hc.mem (fun i => (he i).1) hy' hδ N (fun i => (hN.1 i).trans hm.ge) hEq hdiv

#print axioms PointedPlane.pureThreeOfRealized
end
end Buchi.S4
