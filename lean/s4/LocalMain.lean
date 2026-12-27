import ParamLine
import BoundaryOrbitRoute
import JetGrowth

open Module IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
open scoped Classical
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

/-- An alternative branch input using a leading-form factorization.
Only one positive-weight branch is needed to recover full conjugacy. -/
def FactorGeometry : Prop :=
  ∀ (Y : Roots) (H : ℕ), RootBounds Y H → ¬ NatConsecutive Y → tower 216 ≤ H →
    ∀ (E : Type) [Field E] [CharZero E] (a : Fin 5 → E), CurveRoom a Y H →
      ∃ (ι : Type) (_ : Fintype ι) (P : ι → FourBranch AA) (y : Fin 5 → AA),
      Nonempty (BoundaryIndex P) ∧
      FourBranch.degree P ≤ ((8*(16*M) : ℕ) : ℤ) ∧
      FourBranch.Degree P (FourBranch.degree P) ∧ GaloisRows P y ∧
      FourBranch.PlanePush P (RingHom.id AA) ∧
      (∀ i, a i = (Y i : E) → ∀ p, boundaryRows P p i = 0) ∧
      ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental ℤ (a i) →
        (∀ p, boundaryRows P p i ≠ 0) →
        let K := ℚ⟮a i⟯
        ∀ t : ℕ, 1 ≤ t → t ≤ U (16*M) → K⟮Z t (restrictCoords K a)⟯ = ⊤ →
          BoundaryGood t (boundaryRows P) i →
          ∀ F : Plane, Projected a Y H i t F → BoundaryOrbit.Factors P i t F

theorem FactorGeometry.branches (h : FactorGeometry) : BranchGeometry := by
  intro Y H hY hn hh E _ _ a c
  obtain ⟨ι,_,P,y,⟨q⟩,hd,hm,ho,hp,hc,hf⟩ := h Y H hY hn hh E a c
  exact c.actualBoundary_of_factors q hd hm ho hp hc hf

def HigherSections : Prop :=
  ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
    [Algebra ℚ D] [IsScalarTower ℚ AA D] (P : Plane) (x z : ℤ) (u v : D) (l : ℝ),
    PointedPlane P x z u v → genusImpl AA D = 0 → PlaneOrbit P →
    1 < P.totalDegree → P.totalDegree ≤ B → 1 + coeffLogSup P ≤ l →
    ∀ t : D, Transcendental AA t → AA⟮t⟯ = ⊤ → u ∈ ℚ⟮t⟯ → v ∈ ℚ⟮t⟯ →
      Representatives u v t l

theorem HigherSections.sections (g : HigherSections) : SectionGeometry := by
  intro D _ _ _ _ _ P x z u v l h hg ho hd hl t ht htop hu hv
  by_cases hn : 1 < P.totalDegree
  · exact g D P x z u v l h hg ho hn hd hl t ht htop hu hv
  have hn' := (h.power ho.noRational.degreeZero).2.1
  have hpos : 0 < P.totalDegree := ho.noRational.degreeZero ▸ hn'
  have hu' := h.rank_u ho.noRational
  exact representatives_line (Window.NF.planeHeight P hl).1 ht htop hu hv (.inl (by omega))

theorem integer_height_of_growth (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : FactorGeometry) (sections : HigherSections) (jets : PositiveJets)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_finite hp abc mit boundary.branches sections.sections jets.finite z hz hne

#print axioms FactorGeometry.branches
#print axioms HigherSections.sections
#print axioms integer_height_of_growth
end
end Buchi.S4
