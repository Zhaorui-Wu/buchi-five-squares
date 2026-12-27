import SeedEquation
import SeedClear

/-! Pass from the short relation to the unsplit integral cubic without
changing its abscissa or its constant field. -/
open IntermediateField AlgebraicFunctionFields.V Module NumberField
open MordellPlaneCurves.Arithmetic.PlaneModel MordellPlaneCurves.AbcStatement
open Buchi.S2 Buchi.S4.Window Buchi.S4.Window.NF Buchi.S4.Window.NF.RR
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers

variable {D : Type} [Field D] [Algebra AA D]
  {P : MvPolynomial (Fin 2) ℤ} {u v : D} {q : valuationSubringInProof AA D}
  {E : IntermediateField ℚ AA} [NumberField E] {l : ℝ}

theorem pack_seed (N₂ N₃ : Fin (P.degreeOf 0) → Polynomial E)
    (hl : 1 ≤ l) (hE : finrank ℚ E ≤ B) (g : Set E)
    (hs : IntermediateField.adjoin ℚ g = ⊤) (hh : ∀ z ∈ g, absoluteLogHeight z ≤ (B:ℝ)^75*l)
    (h₂ : NumeratorData N₂ l)
    (hp : PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N₂))
    (he : ShortEquation E (sectionValue (planeA P) (planeQ P) v u N₂)
      (sectionValue (planeA P) (planeQ P) v u N₃) l) :
    Nonempty (Seed E P u v q l) := by
  let _ : Algebra E D := ((algebraMap AA D).comp E.val.toRingHom).toAlgebra
  obtain ⟨c,hc,hheight,heq⟩ := he
  obtain ⟨A,B₀,C,D₀,Z,hA₀,hA,hB,hC,hD,hZ,h⟩ :=
    seed_clear_mem (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) _ _ E⟮u,v⟯
      (sectionValue_mem (planeA P) (planeQ P) v u N₂)
      (sectionValue_mem (planeA P) (planeQ P) v u N₃)
      hl hE hc (hheight 0) (hheight 1) (hheight 2) (hheight 3) (hheight 4) (hheight 5)
      (expand_equation heq)
  exact ⟨⟨hE,g,hs,hh,N₂,h₂,hp,A,B₀,C,D₀,hA₀,hA,hB,hC,hD,Z,hZ,h⟩⟩

#print axioms pack_seed
end
end Buchi.S4
