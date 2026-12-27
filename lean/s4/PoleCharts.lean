import PoleFixed
import PoleOrbitField

open Buchi.S3 IntermediateField AlgebraicFunctionFields.V Module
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


local notation "emb" => HahnSeries.ofPowerSeries ℤ AA

def polarDet (P : Plane) (E : IntermediateField ℚ AA) : Polynomial E :=
  (planeGram (scaledOver E (planeA P) (planeQ P))).det

def Special (v : D) (E : IntermediateField ℚ AA) (P : Plane) (p : valuationSubringInProof AA D) :=
  p.valuationIdentity v < 0 ∨ 0 < p.valuationIdentity
    (Polynomial.aeval v ((polarDet P E).map E.val.toRingHom))

/-- A single normalized Laurent chart. No global family, Galois closure,
selected pole or choice of how many equations to impose. -/
def ChartAt (P : Plane) (u v : D) (φ : K →ₐ[E] AA) (p : valuationSubringInProof AA D)
    (b : Row K) : Prop :=
  ∃ ι : D →ₐ[AA] LaurentSeries AA, (∀ a ≠ 0, (ι a).order = p.valuationIdentity a) ∧
    emb (b.extend φ.toRingHom).abscissa = emb (b.extend φ.toRingHom).scale * ι v ∧
    emb (b.extend φ.toRingHom).ordinate = emb (b.extend φ.toRingHom).scale * ι ((planeA P:D)*u) ∧
    (match b.origin with
     | none => 0 < b.e ∧ (b.e:ℤ) = -p.valuationIdentity v
     | some α => 0 < b.e ∧ (b.e:ℤ) = p.valuationIdentity (v - algebraMap AA D (φ α)) ∧
         Polynomial.aeval α (polarDet P E) = 0)

def ChartSupply (P : Plane) (u v : D) : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E], finrank ℚ E ≤ B →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K)
      (_ : IsGalois E K) (φ : K →ₐ[E] AA),
      ∀ p, Special v E P p → ∃ b : Row K, ChartAt P u v φ p b

def JetEstimate (P : Plane) (u v : D) : Prop :=
  ∀ (E : IntermediateField ℚ AA) [NumberField E] (K : Type) [Field K] [NumberField K]
    [Algebra E K] (φ : K →ₐ[E] AA) (q : valuationSubringInProof AA D) (b : Row K),
    0 < b.e → b.e ≤ B → (∀ c, b.origin = some c → Polynomial.aeval c (polarDet P E) = 0) →
    b.Realized φ v ((planeA P:D)*u) q 2 (4*B^2+8) (P.degreeOf 0) (polarDet P E) →
    b.Puiseux (scaledOver E (planeA P) (planeQ P))

end
end Buchi.S4
