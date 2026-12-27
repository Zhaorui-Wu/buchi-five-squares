import GeometricFrame
import TraceFromRRSection

open IntermediateField AlgebraicFunctionFields.V Module
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S4.Window Buchi.S4.Window.NF
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D} {l : ℝ}

/-- A bounded numerator for the marked abscissa up to the affine change
of coordinates. The denominator is the trace determinant of P itself. -/
def PlaneMark (P : Plane) (u v : D) (l : ℝ) (M : Mark AA D) : Prop :=
  ∃ (E : IntermediateField ℚ AA) (_ : NumberField E)
    (N : Fin (P.degreeOf 0) → Polynomial E) (α β : AA),
    finrank ℚ E ≤ 24*B ∧ NumeratorData N l ∧
    Small M.a (24*B) ((B:ℝ)^70*l) ∧ Small α (24*B) ((B:ℝ)^70*l) ∧
    Small β (24*B) ((B:ℝ)^70*l) ∧
    M.x = algebraMap AA D α * RR.sectionValue (planeA P) (planeQ P) v u N +
      algebraMap AA D β

theorem PointedPlane.markedNorm (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (hd : P.totalDegree ≤ B)
    (hL : 1 + coeffLogSup P ≤ l) {M : Mark AA D}
    (hp : M.q.valuationIdentity v < 0) (hm : PlaneMark P u v l M) :
    MarkedNorm v M l := by
  obtain ⟨E,_,N,α,β,hE,hN,h₀,hα,hβ,hx⟩ := hm
  obtain ⟨_,hn,_,b,hb⟩ := h.power htop
  have : FiniteDimensional AA⟮v⟯ D := Module.Finite.of_basis b
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 h.trans_v
  have hy := planeEquation P u v htop h.generic
  obtain ⟨hl,hA,hc⟩ := planeHeight P hL
  exact markedNormAtPole h₀ hx hα hβ (planeQ P) N hE (htop.trans_le hd) hn
    hl (planeQ_degree P htop) hA hc hN b hb hev hp hy (RR.sectionSpec (planeQ P) N hn b hb hev hy)

/-- The scaled ordinate is not a constant Laurent series, even at an
exceptional point of the trace determinant. -/
theorem PointedPlane.scaled_nonconstant (h : PointedPlane P x z u v)
    (htop : P.degreeOf 0 = P.totalDegree) (ι : D →+* LaurentSeries AA)
    (hι : ∀ a : AA, ι (algebraMap AA D a) = HahnSeries.C a) (c : AA) :
    ι ((planeA P:D)*u) ≠ HahnSeries.C c := by
  have hn : (planeA P : D) ≠ 0 := by
    rw [← map_intCast (algebraMap AA D)]
    exact (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr (h.power htop).1)
  intro he
  apply transcendentalIffRange.mp h.trans
  refine ⟨c / planeA P, ?_⟩
  rw [map_div₀, map_intCast, ← ι.injective (he.trans (hι c).symm),mul_div_cancel_left₀ _ hn]

#print axioms PointedPlane.markedNorm
#print axioms PointedPlane.scaled_nonconstant
end
end Buchi.S4
