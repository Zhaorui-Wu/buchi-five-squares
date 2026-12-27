import EntrySelect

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

/-- One family of rows and one scalar bound per jet suffice to select
both sections. The triple-pole system discards rows, never adds any. -/
theorem PointedPlane.selectEntryPair (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hq : q.valuationIdentity v < 0)
    (hL : 1 + coeffLogSup P ≤ l)
    (b : I → Row K) (hm : m = 4*B^2+8) (hs : Closed E b)
    (φ : K →ₐ[E] AA)
    (hb : ∀ i, (b i).Realized φ v ((planeA P:D)*u) q 2 m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det)
    (hc : Covers b φ v ((planeA P:D)*u) q 2 m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det)
    (hbd : ∀ i, EntryRows.Bounded (b i) l) :
    ∃ N₂ N₃ : Fin (P.degreeOf 0) → Polynomial E, NumeratorData N₂ l ∧ NumeratorData N₃ l ∧
      PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N₂) ∧
      PurePole q 3 (sectionValue (planeA P) (planeQ P) v u N₃) := by
  let Δ := (planeGram (scaledOver E (planeA P) (planeQ P))).det
  let z₀ := constantVector K m (P.degreeOf 0) Δ
  have hdim := h.branch_rank htop hd hg hq (r := 2) (by decide) (by decide) hm b φ hb
  have hline : finrank K (K ∙ z₀) ≤ 1 := (finrank_span_le_card {z₀}).trans (by simp)
  obtain ⟨_,hn,_,w,hw⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  obtain ⟨hl,hA,hcoeff⟩ := planeHeight P hL
  have hdeg := planeQ_degree P htop
  have hy' := monicPoles _ (scaledDegrees (A := planeA P) _ hdeg) (scaledRelation _ hn hy)
  have hδ := gramEvalNe (E := E) (planeQ P) hn w hw hev hy
  have hn' := htop.le.trans hd
  obtain ⟨N,hN,hdiv,hout⟩ := EntryRows.chooseOnBranches b hm hn' hl hbd hs (K ∙ z₀)
    (lt_of_le_of_lt hline (lt_of_lt_of_le (by decide : 1 < 2) hdim))
  have hEq := sectionSpec (planeQ P) N hn w hw hev hy
  have ht := section_trans_of_out h.trans_v hn w hw φ Δ N hEq hout
  have hX := pure_two hg ht
    (hc.mem (fun i => (hbd i).1) hy' hδ N (fun i => (hN.1 i).trans hm.ge) hEq hdiv)
  let d := m + P.degreeOf 0 - Δ.natDegree
  let c (i : I) := (b i).relax d (3-2)
  have hc' := hc.relax (by decide) (by decide : 2 ≤ 3)
  have hdim' := h.branch_rank htop hd hg hq (r := 3) (by decide) (by decide) hm c φ
    (fun i => (hb i).relax (by decide) (by decide))
  let W := Submodule.span K {coeffVector K m N,z₀}
  have hdimW : finrank K W ≤ 2 := span_pair_dimension _ _
  obtain ⟨M,hM,hdiv',hout'⟩ := EntryRows.chooseOnBranches c hm hn' hl
    (fun i => (hbd i).relax d (3-2)) (hs.relax d (3-2)) W
    (lt_of_le_of_lt hdimW (lt_of_lt_of_le (by decide : 2 < 3) hdim'))
  have hEq' := sectionSpec (planeQ P) M hn w hw hev hy
  refine ⟨N,M,hN,hM,hX,pure_three hg hX ?_
    (section_not_affine h.trans_v hn w hw φ Δ N M hEq hEq' hout')⟩
  exact hc'.mem (fun i => (hbd i).1) hy' hδ M (fun i => (hM.1 i).trans hm.ge) hEq' hdiv'

#print axioms PointedPlane.selectEntryPair
end
end Buchi.S4
