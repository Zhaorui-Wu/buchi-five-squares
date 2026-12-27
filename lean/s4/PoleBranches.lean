import SeedDescend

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
def PoleBranches (P : Plane) (u v : D) : Prop :=
  ∃ (q : valuationSubringInProof AA D) (E : IntermediateField ℚ AA) (_ : NumberField E),
    q.valuationIdentity v < 0 ∧ finrank ℚ E ≤ B ∧
      Resolved P u v q E 2 ∧ Resolved P u v q E 3

theorem PointedPlane.frameOfBranches (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hL : 1 + coeffLogSup P ≤ l)
    (data : PoleBranches P u v) : Framed P u v l := by
  obtain ⟨q,E,_,hq,hE,h₂,h₃⟩ := data
  obtain ⟨N₂,N₃,hN,hM,hX,hY⟩ := h.selectPair htop hd hg hq hL h₂ h₃
  obtain ⟨hl,_,_⟩ := planeHeight P hL
  obtain ⟨F,_,g,j,hF,hs,hh,ha⟩ :=
    seed_field hE {a : E | absoluteLogHeight a ≤ (B:ℝ)^75*l} (fun _ h => h)
  obtain ⟨A,hA,hA'⟩ := descend_section j hN hl ha (planeA P) (planeQ P) v u
  obtain ⟨C,hC,hC'⟩ := descend_section j hM hl ha (planeA P) (planeQ P) v u
  rw [← hA'] at hX
  rw [← hC'] at hY
  have heq := h.shortEquation htop hd hg hL hF A C hA hC hX hY
  obtain ⟨f⟩ := pack_seed A C hl hF g hs hh hA hX heq
  exact f.framed hl hg hq

#print axioms PointedPlane.frameOfBranches
end
end Buchi.S4
