import ParamProjectOrbit

/-! A geometric one-orbit interface using the actual residue rows. The
selector needs neither their cardinality nor a separate arithmetic
restriction hypothesis at a possible point of small degree. -/

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S2 Buchi.S2.FourBranch
open Buchi.S2.ProjectChoice IntermediateField Module
open scoped Classical
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers
local notation "Gal" => KA ≃ₐ[ℚ] KA

variable {ι : Type} [Fintype ι] {P : ι → FourBranch KA} {Y : Fin 5 → KA}

abbrev BoundaryIndex (P : ι → FourBranch KA) := {p // mult P p ≠ 0}

def boundaryRows (P : ι → FourBranch KA) (p : BoundaryIndex P) : Fin 5 → KA :=
  residue P p.val

theorem branch_count (P : ι → FourBranch KA) :
    (Fintype.card (BoundaryIndex P) : ℤ) ≤ degree P := by
  unfold BoundaryIndex
  rw [Fintype.card_subtype, Finset.natCast_card_filter, degree]
  refine Finset.sum_le_sum fun p _ => ?_
  have h : 0 ≤ mult P p := Int.natCast_nonneg _
  split <;> omega

/-- All conjugates occur among the boundary images. No injectivity of
the map from branches to images is required. -/
def FullOrbit (P : ι → FourBranch KA) (Y : Fin 5 → KA) : Prop :=
  ∀ σ : Gal, ∃ p, mult P p ≠ 0 ∧ Lift P (RingHom.id KA) (conjugates Y σ) p

theorem branch_chart (hd : 0 < degree P) (hm : Degree P (degree P))
    (ho : GaloisRows P Y) (hf : FullOrbit P Y) (hp : PlanePush P (RingHom.id KA)) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ (∀ p, boundaryRows P p i ≠ 0) ∧
      ∀ t : ℕ, BoundaryGood t (boundaryRows P) i →
        ∀ W U V, HitsProjection W U V (boundaryRows P) i t → SeparatedOrbit W U V := by
  apply choose_orbit_chart hd hm ho hp
  · intro p
    obtain ⟨σ,c,hc,h⟩ := ho p.val p.property
    exact ⟨σ,c,hc,h⟩
  · intro σ
    obtain ⟨p,hp,c,hc,h⟩ := hf σ
    exact ⟨⟨p,hp⟩,c,hc,h⟩

/-- Combine the field generator and the boundary choice. F represents
the field of the first projection, E the function field. -/
theorem select_projection {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {d m : ℕ}
    (hd : 0 < degree P) (hm : Degree P (degree P))
    (ho : GaloisRows P Y) (hf : FullOrbit P Y) (hp : PlanePush P (RingHom.id KA))
    (y : Fin 5 → E) (hgen : adjoin F (Set.range y) = ⊤)
    (he : finrank F E ≤ d) (hb : degree P ≤ (d:ℤ)) (hm' : d ≤ 8*m) :
    ∃ (i : Fin 5) (t : ℕ), (i = 0 ∨ i = 1) ∧ 1 ≤ t ∧ t ≤ ProjectChoice.U m ∧
      (∀ p, boundaryRows P p i ≠ 0) ∧ F⟮Z t y⟯ = ⊤ ∧
      BoundaryGood t (boundaryRows P) i ∧
      ∀ W U V, HitsProjection W U V (boundaryRows P) i t → SeparatedOrbit W U V := by
  obtain ⟨i,hi,hn,hs⟩ := branch_chart hd hm ho hf hp
  have hrow : ∀ p, boundaryRows P p ≠ 0 := fun p hz => hn p (congrFun hz i)
  have hcard : Fintype.card (BoundaryIndex P) ≤ d := by
    exact_mod_cast (branch_count P).trans hb
  obtain ⟨t,h1,h2,hg,_,hgood⟩ :=
    ProjectChoice.choose y hgen (boundaryRows P) hrow i he hcard hm'
  exact ⟨i,t,hi,h1,h2,hn,hg,hgood,hs t hgood⟩

#print axioms select_projection
end
end Buchi.S3.Param
