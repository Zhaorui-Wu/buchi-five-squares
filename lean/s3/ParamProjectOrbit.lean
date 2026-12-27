import ParamProjectContact
import ParamProjectChart

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S2 Buchi.S2.FourBranch
open Buchi.S2.ProjectChoice
open scoped Classical
namespace Buchi.S3.Param
noncomputable section
local notation "KA" => AlgebraicNumbers
local notation "Gal" => KA ≃ₐ[ℚ] KA

variable {ι : Type} [Fintype ι] {P : ι → FourBranch KA}
  {Y : Fin 5 → KA} {i : Fin 5} {t : ℕ} {W U V : Binary}

theorem GaloisRows.boundary (ho : GaloisRows P Y) (hd : 0 < degree P) :
    (∃ j, Y j ≠ 0) ∧ ∀ j, Y j^2 = Y 0^2 + j.val*(Y 1^2-Y 0^2) := by
  have hex : ∃ p, mult P p ≠ 0 := by
    by_contra! hz
    simp [degree,hz] at hd
  obtain ⟨p,hp⟩ := hex
  obtain ⟨σ,hσ⟩ := ho p hp
  obtain ⟨⟨j,hj⟩,h⟩ := hσ.boundary hp
  refine ⟨⟨j,fun he => hj (by simp [he])⟩,fun a => σ.injective ?_⟩
  simpa using h a

omit [Fintype ι] in
theorem GaloisRows.normalized (ho : GaloisRows P Y) (hi : Y i ≠ 0) :
    GaloisRows P (normalizedRow Y i) := by
  intro p hp
  obtain ⟨σ,c,hc,h⟩ := ho p hp
  have hi' := (map_ne_zero σ).mpr hi
  refine ⟨σ,c*σ (Y i),mul_ne_zero hc hi',fun j => ?_⟩
  rw [h]
  change c * σ (Y j) = c * σ (Y i) * σ (Y j / Y i)
  rw [map_div₀,mul_assoc,mul_div_cancel₀ _ hi']

/-- Actual homogeneous projection at a pole, up to a common nonzero
factor. No residue-field or degree condition is imposed. -/
def HitsProjection (W U V : Binary) {I : Type}
    (a : I → Fin 5 → KA) (i : Fin 5) (t : ℕ) : Prop :=
  ∀ x s : KA, x ≠ 0 ∨ s ≠ 0 → MvPolynomial.aeval ![x,s] W = 0 →
    ∃ p c, c ≠ (0:KA) ∧
      MvPolynomial.aeval ![x,s] U = c * a p i ∧
      MvPolynomial.aeval ![x,s] V = c * Z t (a p)

/-- The normalizing chart, and the transfer of any Galois-covariant
homogeneous parametrization to the existing §3 one-orbit entry. -/
theorem projected_orbit
    (hd : 0 < degree P) (hm : Degree P (degree P)) (ho : GaloisRows P Y)
    (hp : PlanePush P (RingHom.id KA)) (hi : Y i ≠ 0)
    (hg : BoundaryGood t (conjugates Y) i)
    (hh : HitsProjection W U V (conjugates Y) i t) : SeparatedOrbit W U V := by
  have hnorm := ho.normalized hi
  obtain ⟨hn,hy⟩ := hnorm.boundary hd
  refine ⟨projectedPole Y i t, normalizedRow Y i, hn, hy, project_fixed hi hg,
    contact_of_rows _ hd hm hnorm hp, ?_⟩
  intro x s hn' hz
  obtain ⟨σ,c,hc,hx,hs⟩ := hh x s hn' hz
  refine ⟨σ,?_⟩
  rw [hx, hs, mul_div_mul_left _ _ hc, Z_conjugate, projectedPole, map_div₀]
  rfl

theorem HitsProjection.conjugate {I : Type} {a : I → Fin 5 → KA}
    (h : HitsProjection W U V a i t)
    (horbit : ∀ p, ∃ (σ : Gal) (c : KA), c ≠ 0 ∧ ∀ j, a p j = c * σ (Y j)) :
    HitsProjection W U V (conjugates Y) i t := by
  intro x s hn hz
  obtain ⟨p,c,hc,hx,hs⟩ := h x s hn hz
  obtain ⟨σ,d,hd,hp⟩ := horbit p
  refine ⟨σ,c*d,mul_ne_zero hc hd,?_,?_⟩
  · rw [hx,hp,mul_assoc]
    rfl
  · rw [hs,Z_scale (b := conjugates Y σ) t hp,mul_assoc]

/-- The separation certificate can be the one on the finite list in
ProjectChoice.choose. A single chart works before t has been chosen. -/
theorem choose_orbit_chart {I : Type} {a : I → Fin 5 → KA}
    (hd : 0 < degree P) (hm : Degree P (degree P)) (ho : GaloisRows P Y)
    (hp : PlanePush P (RingHom.id KA))
    (horbit : ∀ p, ∃ (σ : Gal) (c : KA), c ≠ 0 ∧ ∀ j, a p j = c * σ (Y j))
    (hc : ∀ σ : Gal, ∃ p c, c ≠ (0:KA) ∧ ∀ j, a p j = c * σ (Y j)) :
    ∃ i : Fin 5, (i = 0 ∨ i = 1) ∧ (∀ p, a p i ≠ 0) ∧
      ∀ t : ℕ, BoundaryGood t a i → ∀ W U V, HitsProjection W U V a i t →
        SeparatedOrbit W U V := by
  obtain ⟨hn,hy⟩ := ho.boundary hd
  obtain ⟨i,hi,h⟩ := project_chart hn hy
  refine ⟨i,hi,?_,fun t hg W U V hh => ?_⟩
  · intro p
    obtain ⟨σ,c,hc',he⟩ := horbit p
    rw [he]
    exact mul_ne_zero hc' (h σ)
  · exact projected_orbit hd hm ho hp (h 1) (cover_good hg hc) (hh.conjugate horbit)

#print axioms choose_orbit_chart
end
end Buchi.S3.Param
