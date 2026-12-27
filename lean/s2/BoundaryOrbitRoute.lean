import BoundaryOrbit
import BoundaryRoute

/-! Production of the full orbit in the actual curve interface. Only
one positive-weight branch is supplied; the selected projection chart
and the coverage of all conjugates are consequences. -/

open IntermediateField MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S3.Param Buchi.S4 Buchi.S4.Window Buchi.S5
open scoped Classical
namespace Buchi.S2
open ProjectChoice BoundaryOrbit
noncomputable section
local notation "AA" => AlgebraicNumbers
variable {E : Type} [Field E] [CharZero E] {a : Fin 5 → E} {Y : Roots} {H : ℕ}
  {ι : Type} [Fintype ι] {P : ι → FourBranch AA} {y : Fin 5 → AA}

theorem CurveRoom.actualBoundary_of_hits (c : CurveRoom a Y H) (q : BoundaryIndex P)
    (hdeg : FourBranch.degree P ≤ ((8*(16*M) : ℕ) : ℤ))
    (hm : FourBranch.Degree P (FourBranch.degree P)) (ho : GaloisRows P y)
    (hp : FourBranch.PlanePush P (RingHom.id AA))
    (hconst : ∀ i, a i = (Y i : E) → ∀ p, boundaryRows P p i = 0)
    (hh : ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental ℤ (a i) →
      (∀ p, boundaryRows P p i ≠ 0) →
      let K := ℚ⟮a i⟯
      ∀ t : ℕ, 1 ≤ t → t ≤ U (16*M) → K⟮Z t (restrictCoords K a)⟯ = ⊤ →
        BoundaryGood t (boundaryRows P) i →
        ∀ F : Binary, Projected a Y H i t F →
          aeval ![boundaryRows P q i,Z t (boundaryRows P q)] (BoundaryFactors.top F) = 0 ∧
          HitsProjection (BoundaryFactors.top F) (X 0) (X 1) (boundaryRows P) i t) :
    ActualBoundary a Y H := by
  refine ⟨ι, inferInstance, P, y, hdeg, hm, ho, ?_, hp, hconst, ?_⟩
  · have : Nonempty (BoundaryIndex P) := ⟨q⟩
    have hd : 0 < FourBranch.degree P :=
      lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos (α := BoundaryIndex P)) (branch_count P)
    obtain ⟨hn,hy⟩ := ho.boundary hd
    obtain ⟨i,hi,hnz⟩ := project_chart hn hy
    have hrow (r : BoundaryIndex P) : boundaryRows P r i ≠ 0 := by
      obtain ⟨σ,hσ⟩ := ho r.val r.property
      exact hσ.denom (hnz σ)
    have hx : Transcendental ℤ (a i) :=
      fun ha => hrow q (hconst i (c.toCurveData.specialization_constant i ha) q)
    let K := ℚ⟮a i⟯
    obtain ⟨hfin,hbound⟩ := c.degree i hi hx
    have hc : Fintype.card (BoundaryIndex P) ≤ 8*(16*M) := by
      exact_mod_cast (branch_count P).trans hdeg
    refine full_of_row ho (q := q) (full_of_hits (restrictCoords K a)
      (restrictCoords_gen K a) q hrow hbound hc (le_refl (8*(16*M))) ?_)
    intro t ht hu hg hb
    obtain ⟨F,hF,_⟩ := c.planesRoom i hi t ht hu
    exact ⟨BoundaryFactors.top F,hh i hi hx hrow t ht hu hg hb F hF⟩
  · intro i hi hx hrow K t ht hu hg hb F hF D _ _ _ u v _ _
    exact (hh i hi hx hrow t ht hu hg hb F hF).2

theorem CurveRoom.actualBoundary_of_factors (c : CurveRoom a Y H) (q : BoundaryIndex P)
    (hdeg : FourBranch.degree P ≤ ((8*(16*M) : ℕ) : ℤ))
    (hm : FourBranch.Degree P (FourBranch.degree P)) (ho : GaloisRows P y)
    (hp : FourBranch.PlanePush P (RingHom.id AA))
    (hconst : ∀ i, a i = (Y i : E) → ∀ p, boundaryRows P p i = 0)
    (hfact : ∀ i : Fin 5, (i = 0 ∨ i = 1) → Transcendental ℤ (a i) →
      (∀ p, boundaryRows P p i ≠ 0) →
      let K := ℚ⟮a i⟯
      ∀ t : ℕ, 1 ≤ t → t ≤ U (16*M) → K⟮Z t (restrictCoords K a)⟯ = ⊤ →
        BoundaryGood t (boundaryRows P) i →
        ∀ F : Binary, Projected a Y H i t F → Factors P i t F) :
    ActualBoundary a Y H := by
  apply c.actualBoundary_of_hits q hdeg hm ho hp hconst
  intro i hi hx hrow K t ht hu hg hb F hF
  have hf := hfact i hi hx hrow t ht hu hg hb F hF
  exact ⟨hf.root q,hf.hits hrow⟩

#print axioms CurveRoom.actualBoundary_of_factors
end
end Buchi.S2
