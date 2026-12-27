import SeedShort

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


/-- Data for a pole of the chosen projection. No bound on the degree
of the auxiliary Galois field used to read all branches is required. -/
def LocalData (P : Plane) (u v : D) (l : ℝ) : Prop :=
  ∃ (q : valuationSubringInProof AA D) (E : IntermediateField ℚ AA) (_ : NumberField E) (g : Set E),
    q.valuationIdentity v < 0 ∧ finrank ℚ E ≤ B ∧ IntermediateField.adjoin ℚ g = ⊤ ∧
      (∀ z ∈ g, absoluteLogHeight z ≤ (B:ℝ)^75*l) ∧
      Resolved P u v q E 2 ∧ Resolved P u v q E 3

theorem PointedPlane.frameOfLocal (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hL : 1 + coeffLogSup P ≤ l)
    (data : LocalData P u v l) : Framed P u v l := by
  obtain ⟨q,E,_,g,hq,hE,hs,hh,h₂,h₃⟩ := data
  obtain ⟨N₂,N₃,hN,hM,hX,hY⟩ := h.selectPair htop hd hg hq hL h₂ h₃
  have heq := h.shortEquation htop hd hg hL hE N₂ N₃ hN hM hX hY
  obtain ⟨hl,_,_⟩ := planeHeight P hL
  obtain ⟨f⟩ := pack_seed N₂ N₃ hl hE g hs hh hN hX heq
  exact f.framed hl hg hq

#print axioms PointedPlane.frameOfLocal
end
end Buchi.S4
