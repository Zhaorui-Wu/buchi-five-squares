import JetDegrees
import JetEquation

open Module IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

variable {D : Type} [Field D] [Algebra AA D] [submoduleInProof_4 AA D]
  {P : Plane} {x z : ℤ} {u v : D}

open Buchi.S5 Buchi.S11.Source06 Buchi.S2.ProjectChoice Buchi.S3.Param

open Buchi.S4.Window.NF Buchi.S4.Window.NF.RR

/-- A finite Eisenstein estimate for one formal root of a monic equation.
No distinguished place, curve normalization, rank assumption, genus,
field-of-definition bound, or simultaneous choice of conjugates. -/
def FiniteEisenstein : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E] (K : Type) [Field K]
    [NumberField K] [Algebra E K] (n : ℕ) (p : Fin n → Polynomial E) (b : Row K),
    0 < n → n ≤ B → (∀ i, (p i).natDegree ≤ n-i.val) →
    (planeGram p).det ≠ 0 → 0 < b.e → b.e ≤ B → b.order ≤ 6*B^3 →
    (∀ α, b.origin = some α → Polynomial.aeval α (planeGram p).det = 0) →
    b.LocalEquation p → b.Puiseux p

theorem FiniteEisenstein.jets (g : FiniteEisenstein) : JetGeometry := by
  intro D _ _ _ P x z u v h _ ht hd E _ K _ _ _ φ q b he he' hα hr
  obtain ⟨hδ,hdeg,hn⟩ := h.jetDegrees ht E
  have hB := ht.le.trans hd
  obtain ⟨s,hs⟩ := hr.cut
  have hcut : b.order ≤ 6*B^3 :=
    hs.le.trans (b.threshold_le s _ hδ he' rfl hB (gramDegree _ hdeg hB))
  exact g E K _ _ b hn hB hdeg hδ he he' hcut hα (h.jetEquation ht hr)

theorem integer_height_of_finite (hp : PrimeBudget)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (boundary : BranchGeometry) (sections : SectionGeometry) (jets : FiniteEisenstein)
    (z : Fin 5 → ℤ) (hz : BuchiFive z) (hne : ¬ Consecutive z) :
    ∀ i, (z i).natAbs < tower 216 :=
  integer_height_of_jets hp abc mit boundary sections jets.jets z hz hne

#print axioms FiniteEisenstein.jets
#print axioms integer_height_of_finite
end
end Buchi.S4
