import EntryMain
import EntryPair

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

open scoped Classical
open Buchi.S2 Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

/-- The geometric descent only needs the individual finitely many height
bounds. Conjugate rows live in one Galois field, and the height transfer is
independent of its degree. No global Eisenstein estimate is required. -/
theorem FiniteEntries.frame (g' : FiniteEntries) : FrameGeometry := by
  intro D _ _ _ P x z u v l h hg ht hd hL
  have hs := (h.geometricCharts ht).supply h ht hd
  obtain ⟨q,E,_,hq,hE,hf⟩ := h.anchor ht hd hs
  obtain ⟨L,_,_,_,_,φ,hc⟩ := hs E hE
  let J := {p : valuationSubringInProof AA D | Special v E P p}
  let _ : Fintype J := (exceptional_finite v ((polarDet P E).map E.val.toRingHom)).fintype
  choose b he hα hb using fun p : J => (hc p.val p.property).elim fun b h' =>
    ChartAt.toRow h ht hd h' q
  let W := J × (L ≃ₐ[E] L)
  let c (i : W) := (b i.1).conj i.2
  have hr (i : W) : (c i).Realized φ v ((planeA P:D)*u) q 2 (4*B^2+8)
      (P.degreeOf 0) (polarDet P E) :=
    hf.realized h (b := b i.1) ⟨i.1.val,hb i.1⟩ i.2
  have hc' (i : W) := (b i.1).conj_origin i.2 (polarDet P E) (hα i.1)
  have hcov : Covers c φ v ((planeA P:D)*u) q 2 (4*B^2+8) (P.degreeOf 0) (polarDet P E) := by
    intro p hp
    let i : J := ⟨p,hp⟩
    refine ⟨(i,1),?_⟩
    dsimp only [c]
    rw [Row_identity]
    exact hb i
  obtain ⟨hl,hA,hcoeff⟩ := planeHeight P hL
  obtain ⟨hδ,hdeg,hn⟩ := h.jetDegrees ht E
  have hB := ht.le.trans hd
  have hbd (i : W) : EntryRows.Bounded (c i) l := by
    obtain ⟨s,hs'⟩ := (hr i).cut
    have hcut : (c i).order ≤ 6*B^3 :=
      hs'.le.trans ((c i).threshold_le s _ hδ (he i.1).2 rfl hB (gramDegree _ hdeg hB))
    have hpu := g' E L _ _ (c i) hn hB hdeg hδ (he i.1).1 (he i.1).2 hcut
      (hc' i) (h.jetEquation ht (hr i))
    exact EntryRows.rowFromPlane (planeQ P) _ hn hB hl (planeQ_degree P ht) hA hcoeff
      hδ (hc' i) (he i.1).1 (he i.1).2 hcut hpu
  obtain ⟨N₂,N₃,hN,hM,hX,hY⟩ := h.selectEntryPair ht hd hg hq hL c rfl
    (orbit_closed b) φ hr hcov hbd
  obtain ⟨F,_,g,j,hF,hs,hh,ha⟩ :=
    seed_field hE {a : E | absoluteLogHeight a ≤ (B:ℝ)^75*l} (fun _ h => h)
  obtain ⟨A,hA,hA'⟩ := descend_section j hN hl ha (planeA P) (planeQ P) v u
  obtain ⟨C,hC,hC'⟩ := descend_section j hM hl ha (planeA P) (planeQ P) v u
  rw [← hA'] at hX
  rw [← hC'] at hY
  have heq := h.shortEquation ht hd hg hL hF A C hA hC hX hY
  obtain ⟨f⟩ := pack_seed A C hl hF g hs hh hA hX heq
  exact f.framed hl hg hq

theorem integer_height_of_entries (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (sections : SectionGeometry) (jets : FiniteEntries)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_frames hp abc mit boundary sections.param jets.frame z hz hne

#print axioms FiniteEntries.frame
#print axioms integer_height_of_entries
end
end Buchi.S4
