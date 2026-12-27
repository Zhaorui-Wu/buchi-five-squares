import TraceFromRR
import PointedMark
import MarkFormula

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

/-- The same numerator, field and affine parameters certify the
quantitative bound and the field of definition of the marked formula. -/
theorem PointedPlane.markOfBranches (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ l) (hE : finrank ℚ E ≤ 6*B)
    (r : I → Row K) (hm : m = 4*B^2+8) (hs : Closed E r)
    (he : ∀ i, 0 < (r i).e ∧ (r i).e ≤ B)
    (hα : ∀ i c, (r i).origin = some c →
      Polynomial.aeval c (planeGram (scaledOver E (planeA P) (planeQ P))).det = 0)
    (ho : ∀ i, ∃ b, (r i).order = (r i).threshold m (P.degreeOf 0) b
      (planeGram (scaledOver E (planeA P) (planeQ P))).det)
    (hpu : ∀ i, (r i).Puiseux (scaledOver E (planeA P) (planeQ P)))
    (W : Submodule K (Fin (P.degreeOf 0) × Fin (m+1) → K))
    (hdim : finrank K W < finrank K (solutions (system (P.degreeOf 0) m (below r))))
    (hcoord : ∀ N : Fin (P.degreeOf 0) → Polynomial E, NumeratorData N l →
      (∀ i, PowerSeries.X ^ (r i).order ∣ (r i).expand m N) → coeffVector K m N ∉ W →
      ∃ (M : Mark AA D) (a α β : E), M.q.valuationIdentity v < 0 ∧ (a:AA) = M.a ∧
        M.x = algebraMap AA D (α:AA) * sectionValue (planeA P) (planeQ P) v u N +
          algebraMap AA D (β:AA) ∧
        absoluteLogHeight a ≤ (B:ℝ)^70*l ∧ absoluteLogHeight α ≤ (B:ℝ)^70*l ∧
        absoluteLogHeight β ≤ (B:ℝ)^70*l) :
    ∃ M : Mark AA D, M.q.valuationIdentity v < 0 ∧
      PlaneMark P u v l M ∧ MarkFormula E P u v M := by
  obtain ⟨_,hn,_,b,hb⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis b
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  obtain ⟨hl,hA,hc⟩ := planeHeight P hL
  obtain ⟨N,hN,hdiv,hout⟩ := choosePlaneNumerator (planeQ P) (htop.trans_le hd) hn hl
    (planeQ_degree P htop) hA hc b hb hev hy r hm hs he hα ho hpu W hdim
  obtain ⟨M,a,α,β,hp,ha,hx,ha',hα',hβ'⟩ := hcoord N hN hdiv hout
  have hE' : finrank ℚ E ≤ 24*B := hE.trans (Nat.mul_le_mul_right B (by decide))
  refine ⟨M,hp,⟨E,‹_›,N,α,β,hE',hN,⟨E,‹_›,a,ha,hE',ha'⟩,
    ⟨E,‹_›,α,rfl,hE',hα'⟩,⟨E,‹_›,β,rfl,hE',hβ'⟩,hx⟩,?_,N,α,β,hx⟩
  rw [← ha]
  exact a.property

#print axioms PointedPlane.markOfBranches
end
end Buchi.S4
