import ParamProject
import ProjectionRoom
import ParamPrimitiveOrbit

/-! Select the chart before fixing the base field.  A coordinate
algebraic over the constants must equal its specialized integer, so
it cannot have a nonzero homogeneous residue at infinity. -/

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

theorem CurveData.specialization_constant (c : CurveData a Y H)
    (i : Fin 5) (h : IsAlgebraic ℤ (a i)) : a i = (Y i : E) := by
  have ha : IsAlgebraic ℚ (a i) := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mp h
  have hi : IsIntegral ℚ (a i - (Y i : E)) := ha.isIntegral.sub (isIntegral_natCast _)
  let q := minpoly ℚ (a i - (Y i : E))
  let z : MvPolynomial (Fin 5) ℚ := X i - (Y i : MvPolynomial (Fin 5) ℚ)
  have he : aeval a (Polynomial.aeval z q) = 0 := by
    rw [← Polynomial.aeval_algHom_apply,show aeval a z = a i - (Y i : E) by simp [z]]
    exact minpoly.aeval _ _
  have hs : aeval (fun j => ((Y j : ℤ) : ℚ)) (Polynomial.aeval z q) = 0 :=
    c.spec _ he
  rw [← Polynomial.aeval_algHom_apply,show aeval (fun j => ((Y j : ℤ) : ℚ)) z = 0 by
    simp [z]] at hs
  exact sub_eq_zero.mp ((minpoly.coeff_zero_eq_zero hi).mp
    ((Polynomial.coeff_zero_eq_aeval_zero q).trans hs))

/-- A geometric realization need only supply the coverage of infinity
for primitive, separating projections, and only in the genus-zero case.
All finite lists below are indexed by the actual branches, without
identifying distinct branches with the same image. -/
def ActualBoundary (a : Fin 5 → E) (Y : Roots) (H : ℕ) : Prop :=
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
            HitsProjection (homogeneousComponent F.totalDegree F) (X 0) (X 1)
              (boundaryRows P) i t

theorem CurveRoom.boundaryRoute (c : CurveRoom a Y H) (h : ActualBoundary a Y H) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ Transcendental ℤ (a i) ∧
    let K := ℚ⟮a i⟯
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ U (16*M) ∧ K⟮Z t (restrictCoords K a)⟯ = ⊤ ∧
      ∀ F : Plane, Projected a Y H i t F →
        ∀ (D : Type) [Field D] [Algebra AA D] [submoduleInProof_4 AA D] (u v : D),
          PointedPlane F (Y i) (Z t (fun j => (Y j:ℤ))) u v →
          genusImpl AA D = 0 → PlaneOrbit F := by
  obtain ⟨ι,_,P,y,hdeg,hm,ho,hf,hp,hconst,hproj⟩ := h
  obtain ⟨p,hp₀,_⟩ := hf 1
  let q : BoundaryIndex P := ⟨p,hp₀⟩
  have : Nonempty (BoundaryIndex P) := ⟨q⟩
  have hd : 0 < FourBranch.degree P :=
    lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos (α := BoundaryIndex P)) (branch_count P)
  obtain ⟨i,hi,hn,hs⟩ := branch_chart hd hm ho hf hp
  have hx : Transcendental ℤ (a i) :=
    fun ha => hn q (hconst i (c.toCurveData.specialization_constant i ha) q)
  let K := ℚ⟮a i⟯
  obtain ⟨hfin,hbound⟩ := c.degree i hi hx
  have hc : Fintype.card (BoundaryIndex P) ≤ 8*(16*M) := by
    exact_mod_cast (branch_count P).trans hdeg
  have hrow : ∀ r, boundaryRows P r ≠ 0 := fun r hz => hn r (congrFun hz i)
  obtain ⟨t,ht,hu,hg,_,hb⟩ := ProjectChoice.choose (restrictCoords K a)
    (restrictCoords_gen K a) (boundaryRows P) hrow i hbound hc (le_refl (8*(16*M)))
  refine ⟨i,hi,hx,t,ht,hu,hg,?_⟩
  intro F hF D _ _ _ u v hf' hz
  exact hs t hb _ _ _ (hproj i hi hx hn t ht hu hg hb F hF D u v hf' hz)

#print axioms CurveRoom.boundaryRoute
end
end Buchi.S2
