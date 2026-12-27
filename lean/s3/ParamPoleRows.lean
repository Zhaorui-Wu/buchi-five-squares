import JetMain

/-! For the complete linear series each chart is its own distinguished
place. Both the place and allowance are transported by conjugation. -/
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

def poleAllowance (v : D) (q : valuationSubringInProof AA D) : ℕ :=
  (-q.valuationIdentity v).toNat

def CompleteRow (P : Plane) (u v : D) (φ : K →ₐ[E] AA)
    (q : valuationSubringInProof AA D) (b : Row K) : Prop :=
  b.RealizedAt φ v ((planeA P:D)*u) q (poleAllowance v q)
    (4*B^2+8) (P.degreeOf 0) (polarDet P E) q

theorem ChartAt.complete (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    {b : Row K} {φ : K →ₐ[E] AA} (hb : ChartAt P u v φ q b) :
    ∃ c : Row K, (0 < c.e ∧ c.e ≤ B) ∧
      (∀ z, c.origin = some z → Polynomial.aeval z (polarDet P E) = 0) ∧
      CompleteRow P u v φ q c := by
  obtain ⟨c,he,hα,ι,hv,hx,hy,_⟩ := hb.toRow h ht hd q
  let d := { c with order := c.threshold (4*B^2+8) (P.degreeOf 0) (poleAllowance v q) (polarDet P E) }
  exact ⟨d,he,hα,ι,hv,hx,hy,by rw [if_pos rfl]; rfl⟩

theorem CompleteRow.conj (h : PointedPlane P x z u v)
    {b : Row K} {φ : K →ₐ[E] AA} (hb : CompleteRow P u v φ q b)
    (σ : K ≃ₐ[E] K) : ∃ p, CompleteRow P u v φ p (b.conj σ) := by
  obtain ⟨e,he⟩ := h.chart
  obtain ⟨τ,_,hmap⟩ := poleLiftAuto φ σ
  obtain ⟨ι,hv,hx,hy,ho⟩ := hb
  obtain ⟨p,ι',hv',hm⟩ := he.exists_poleConj h τ q ι hv
  have hp : poleAllowance v p = poleAllowance v q := by
    unfold poleAllowance
    rw [← hv' _ h.trans_v.ne_zero, ← hv _ h.trans_v.ne_zero]
    have hι := hm v
    rw [he.conjD_v] at hι
    rw [hι,conjugate_order]
  refine ⟨p,ι',hv',?_,?_,?_⟩
  · rw [b.conj_abscissa φ σ τ hmap,b.conj_scale φ σ τ hmap,hx,map_mul,← hm,he.conjD_v]
  · rw [b.conj_ordinate φ σ τ hmap,b.conj_scale φ σ τ hmap,hy,map_mul,← hm,
      map_mul,map_intCast,he.conjD_u]
  · rw [b.conj_threshold,if_pos rfl,hp]
    rw [if_pos rfl] at ho
    exact ho

def CompleteRows (P : Plane) (u v : D) (φ : K →ₐ[E] AA) (b : I → Row K) : Prop :=
  (∀ i, 0 < (b i).e ∧ ∃ p, CompleteRow P u v φ p (b i)) ∧
  (∀ p, Special v E P p → ∃ i, CompleteRow P u v φ p (b i))

theorem PointedPlane.completeRows (h : PointedPlane P x z u v)
    (ht : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hl : 1 + coeffLogSup P ≤ l) (hj : FiniteEisenstein)
    (E : IntermediateField ℚ AA) [NumberField E] (hE : finrank ℚ E ≤ B) :
    ∃ (L J : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
        (_ : IsGalois E L) (_ : Fintype J) (c : J → Row L) (φ : L →ₐ[E] AA),
        Closed E c ∧ (∀ i, (c i).Bounded l) ∧ CompleteRows P u v φ c := by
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
    have hu := hj E L _ _ (c i) hn hB hdeg hδ he'.1 he'.2 hcut hc' (h.jetEquation ht hm)
    obtain ⟨hl',hA,hQ⟩ := planeHeight P hl
    exact rowFromPlane _ _ hn hB hl' (planeQ_degree P ht) hA hQ hδ hc' he'.1 he'.2 hcut hu
  · intro p hp
    let i : J := ⟨p,hp⟩
    refine ⟨(i,1),?_⟩
    dsimp only [c]
    rw [Row_identity]
    exact hb i

#print axioms PointedPlane.completeRows
end
end Buchi.S4
