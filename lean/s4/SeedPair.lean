import TraceRankThree
import FrameFromSeed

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


def Resolved (P : Plane) (u v : D) (q : valuationSubringInProof AA D)
    (E : IntermediateField ℚ AA) [NumberField E] (r : ℕ) : Prop :=
  ∃ (K I : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K)
    (_ : IsGalois E K) (_ : Fintype I) (b : I → Row K) (m : ℕ) (φ : K →ₐ[E] AA),
    m = 4*B^2+8 ∧ Closed E b ∧
    (∀ i, 0 < (b i).e ∧ (b i).e ≤ B) ∧
    (∀ i c, (b i).origin = some c →
      Polynomial.aeval c (planeGram (scaledOver E (planeA P) (planeQ P))).det = 0) ∧
    (∀ i, (b i).Realized φ v ((planeA P:D)*u) q r m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det) ∧
    Covers b φ v ((planeA P:D)*u) q r m (P.degreeOf 0)
      (planeGram (scaledOver E (planeA P) (planeQ P))).det ∧
    (∀ i, (b i).Puiseux (scaledOver E (planeA P) (planeQ P)))

theorem PointedPlane.selectPair (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hq : q.valuationIdentity v < 0)
    (hL : 1 + coeffLogSup P ≤ l)
    (h₂ : Resolved P u v q E 2) (h₃ : Resolved P u v q E 3) :
    ∃ N₂ N₃ : Fin (P.degreeOf 0) → Polynomial E, NumeratorData N₂ l ∧ NumeratorData N₃ l ∧
      PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N₂) ∧
      PurePole q 3 (sectionValue (planeA P) (planeQ P) v u N₃) := by
  obtain ⟨K₂,I₂,_,_,_,_,_,b,m,φ,hm,hs,he,hα,hb,hc,hpu⟩ := h₂
  obtain ⟨N₂,hN,hX⟩ := h.pureOfRealized htop hd hg hq hL b hm hs he hα φ hb hc hpu
  obtain ⟨K₃,I₃,_,_,_,_,_,g,t,ψ,ht,hs',he',hα',hb',hc',hpu'⟩ := h₃
  obtain ⟨N₃,hM,hY⟩ :=
    h.pureThreeOfRealized htop hd hg hq hL N₂ hX g ht hs' he' hα' ψ hb' hc' hpu'
  exact ⟨N₂,N₃,hN,hM,hX,hY⟩

#print axioms PointedPlane.selectPair
end
end Buchi.S4
