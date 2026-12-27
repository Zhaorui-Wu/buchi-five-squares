import ParamPoleRows
import ParamSharpRows
import ParamSharpCoeff
import JetSeparable
import JetDiffApply

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ} {m : ℕ}

open scoped Classical
open Buchi.S4.Window.NF.RR.JD

/-- Complete linear series over a bounded base field. The coefficient
estimates hold for every row, including conjugates, before taking the
rational kernel and with no residual Eisenstein assumption. -/
theorem PointedPlane.completeEntryRows (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hl : 1 + coeffLogSup P ≤ l)
    (E : IntermediateField ℚ AA) [NumberField E] (hE : finrank ℚ E ≤ B) :
    ∃ (L J : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
        (_ : IsGalois E L) (_ : Fintype J) (c : J → Row L) (φ : L →ₐ[E] AA),
        Closed E c ∧ (∀ i, Sharp.Bounded (c i) l) ∧ CompleteRows P u v φ c := by
  obtain ⟨L,_,_,_,_,φ,hc⟩ := (h.geometricCharts ht).supply h ht hd E hE
  let J := {p : valuationSubringInProof AA D | Special v E P p}
  let _ : Fintype J := (exceptional_finite v ((polarDet P E).map E.val.toRingHom)).fintype
  choose b he hα hb using fun p : J => (hc p.val p.property).elim fun b h' =>
    ChartAt.complete h ht hd h'
  let W := J × (L ≃ₐ[E] L)
  let c (i : W) := (b i.1).conj i.2
  have hr (i : W) : ∃ p, CompleteRow P u v φ p (c i) := (hb i.1).conj h i.2
  refine ⟨L,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,c,
    φ,orbit_closed b,?_,fun i => ⟨(he i.1).1, hr i⟩,?_⟩
  · intro i
    obtain ⟨p,hr'⟩ := hr i
    have hm : (c i).Realized φ v ((planeA P:D)*u) p (poleAllowance v p)
      (4*B^2+8) (P.degreeOf 0) (polarDet P E) := ⟨p,hr'⟩
    obtain ⟨hδ,hdeg,hn⟩ := h.jetDegrees ht E
    have hB := ht.le.trans hd
    obtain ⟨s,hs⟩ := hm.cut
    have hc' := (b i.1).conj_origin i.2 (polarDet P E) (hα i.1)
    have he' : 0 < (c i).e ∧ (c i).e ≤ B := he i.1
    have hcut := hs.le.trans ((c i).threshold_le s _ hδ he'.2 rfl hB (gramDegree _ hdeg hB))
    obtain ⟨hl',hA,hQ⟩ := planeHeight P hl
    have hq := planeQ_degree P ht
    have hx := fun z hz => discriminantHeight (planeQ P) hB hl' hq hA hQ hδ (hc' z hz)
    have hP := Sharp.localPlaneBound _ hl' (scaledControl E (planeQ P) hB hl' hq hA hQ) hx
    obtain ⟨a,ha,hv⟩ := equation_BiBound _ (c i) hB hdeg he'.1
    refine ⟨he'.1,hcut,hx,fun t ht' => ?_⟩
    exact Sharp.coeff_height hn hB (equation_monic _ (c i)) (equation_box _ (c i) hB hdeg he'.2)
      (equation_degree _ (c i)) (equation_separable _ (c i) hn hdeg hδ he'.1)
      (equation_at (h.jetEquation ht hm)) hl' ⟨a,ha.mono hP,hv⟩ (ht'.trans hcut)
  · intro p hp
    let i : J := ⟨p,hp⟩
    refine ⟨(i,1),?_⟩
    dsimp only [c]
    rw [Row_identity]
    exact hb i

#print axioms PointedPlane.completeEntryRows
end
end Buchi.S4
