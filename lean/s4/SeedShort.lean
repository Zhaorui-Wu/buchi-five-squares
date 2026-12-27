import SeedLinear
import SeedMatrixAction
import SeedPair
import SeedPack

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Window.NF Window.NF.RR NumberField Module Buchi.S3 MordellPlaneCurves.AbcStatement
local notation "PS" => PowerSeries AA
variable {E : IntermediateField ℚ AA} [NumberField E] {m : Mark AA D}
    {l : ℝ} {e : D →ₐ[AA] LaurentSeries AA} {r w : PS}

variable {K : IntermediateField ℚ AA} [NumberField K] {q : valuationSubringInProof AA D}
local notation "inc" => IntermediateField.inclusion


theorem PointedPlane.shortEquation (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hg : genusImpl AA D = 1) (hL : 1 + coeffLogSup P ≤ l)
    (hE : finrank ℚ E ≤ B) (N₂ N₃ : Fin (P.degreeOf 0) → Polynomial E)
    (h₂ : NumeratorData N₂ l) (h₃ : NumeratorData N₃ l)
    (hX : PurePole q 2 (sectionValue (planeA P) (planeQ P) v u N₂))
    (hY : PurePole q 3 (sectionValue (planeA P) (planeQ P) v u N₃)) :
    ShortEquation E (sectionValue (planeA P) (planeQ P) v u N₂)
      (sectionValue (planeA P) (planeQ P) v u N₃) l := by
  obtain ⟨_,hn,_,w,hw⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis w
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  obtain ⟨hl,hA,hcoeff⟩ := planeHeight P hL
  have hn' := htop.trans_le hd
  have hc := scaledControl E (planeQ P) hn' hl (planeQ_degree P htop) hA hcoeff
  exact short_of_matrices hg hX hY _ N₂ N₃ hn hn' hE hl hc h₂ h₃
    (fun c => (seed_matrix_iff (planeQ P) N₂ N₃ hn w hw hev hy c).mp)
    (fun c => (seed_matrix_zero_iff (planeQ P) N₂ N₃ hn w hw hev hy c).mpr)

#print axioms PointedPlane.shortEquation
end
end Buchi.S4
