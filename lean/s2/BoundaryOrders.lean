import BoundaryRoute
import BoundaryFactorsOrders
open IntermediateField MvPolynomial AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S3.Param Buchi.S4 Buchi.S4.Window Buchi.S5
open scoped Classical
namespace Buchi.S2
open ProjectChoice
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}

open BoundaryFactors

def BoundaryOrders (a : Fin 5 → E) (Y : Roots) (H : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → FourBranch AA) (y : Fin 5 → AA),
    FourBranch.degree P ≤ ((8*(16*M) : ℕ) : ℤ) ∧
    FourBranch.Degree P (FourBranch.degree P) ∧
    GaloisRows P y ∧ FullOrbit P y ∧ FourBranch.PlanePush P (RingHom.id AA) ∧
    (∀ i, a i = (Y i : E) → ∀ p, boundaryRows P p i = 0) ∧
    ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental ℤ (a i) →
      (∀ p, boundaryRows P p i ≠ 0) →
      let K := ℚ⟮a i⟯
      ∀ t : ℕ, 1 ≤ t → t ≤ U (16*M) → K⟮Z t (restrictCoords K a)⟯ = ⊤ →
        BoundaryGood t (boundaryRows P) i →
        ∀ F : Plane, Projected a Y H i t F →
          ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D] (u v : D),
            PointedPlane F (Y i) (Z t (fun j => (Y j:ℤ))) u v →
            genusImpl AA D = 0 →
            (F.totalDegree : ℤ) ≤ FourBranch.degree P ∧
            ∀ p : BoundaryIndex P, mass P i t (slope P i t p.val) ≤
              (chart F).rootMultiplicity (slope P i t p.val)

theorem BoundaryOrders.actual (h : BoundaryOrders a Y H) : ActualBoundary a Y H := by
  obtain ⟨ι,_,P,y,hdeg,hm,ho,hf,hp,hconst,hord⟩ := h
  refine ⟨ι,inferInstance,P,y,hdeg,hm,ho,hf,hp,hconst,?_⟩
  intro i hi hx hs K t ht hu hk hb F hF D _ _ _ u v f hg
  obtain ⟨hd,hroots⟩ := hord i hi hx hs t ht hu hk hb F hF D u v f hg
  exact hits_of_branch_orders hs hF.positive hd hroots

#print axioms BoundaryOrders.actual
end
end Buchi.S2
