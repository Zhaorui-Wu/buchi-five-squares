import GeometricExtend
import MarkPhysical

open IntermediateField AlgebraicFunctionFields.V MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
open Buchi.S2 Buchi.S4.Window
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ

/-- A genuine one-variable field with the chosen integer point and
the two geometric coordinates. The genus is the Riemann–Roch genus. -/
structure PointedPlane {D : Type} [Field D] [Algebra AA D]
    [submoduleInProof_4 AA D] (P : Plane) (x z : ℤ) (u v : D) : Prop where
  irreducible : Irreducible (map (algebraMap ℤ AA) P)
  physical : eval ![x,z] P = 0
  smooth : eval ![x,z] (pderiv 0 P) ≠ 0
  generic : aeval ![u,v] P = 0
  gen : AA⟮u,v⟯ = ⊤
  trans : Transcendental AA u
  genus : genusImpl AA D = 0 ∨ genusImpl AA D = 1

variable {D : Type} [Field D] [Algebra AA D] {P : Plane} {x z : ℤ} {u v : D}

theorem geometric_eq (P : Plane) : geometric P = map (algebraMap ℤ AA) P := by
  rw [geometric,MvPolynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ AA]

theorem plane_map_zero (h : aeval ![u,v] P = 0) :
    aeval ![u,v] (map (algebraMap ℤ AA) P) = 0 := by
  rw [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq ℤ AA D,← aeval_def,h]

theorem PointedPlane.expansion [submoduleInProof_4 AA D]
    (h : PointedPlane P x z u v) :
    ∃ (ι : D →+* LaurentSeries AA) (s : PowerSeries ℚ),
      (∀ c : AA, ι (algebraMap AA D c) = HahnSeries.C c) ∧
      ι u = rationalGerm s ∧ s.constantCoeff = x ∧
      ι v = rationalGerm (PowerSeries.C (z:ℚ)+PowerSeries.X) :=
  markPhysical P x z h.physical h.smooth h.irreducible u v h.trans h.gen (plane_map_zero h.generic)

open S2.ProjectChoice in
theorem pointed_of_low {E : Type} [Field E] [CharZero E]
    {a : Fin 5 → E} {Y : S5.Roots} {H t : ℕ} {i : Fin 5}
    (p : LowPlane a Y H i t P) (ht : Transcendental ℤ (a i)) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra AA D) (_ : submoduleInProof_4 AA D) (u v : D),
      PointedPlane P (Y i) (Z t (fun j => (Y j:ℤ))) u v := by
  obtain ⟨D,_,_,u,v,hu,hg,hz⟩ := planeExtend _ _ P ht p.generic
  let : submoduleInProof_4 AA D := planeFinite hu p.irr.ne_zero hz hg
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap AA D).injective
  have hq : Transcendental ℚ u := fun h => hu ((IsFractionRing.isAlgebraic_iff ℤ ℚ D).mpr h)
  have ht' := hq.extendScalars AA
  have hm : aeval ![u,v] (geometric P) = 0 := by rw [geometric_eq]; exact plane_map_zero hz
  have hl := p.genus D u v _ ht' hg hm publicGenus
  refine ⟨D,inferInstance,inferInstance,inferInstance,u,v,?_,p.actual,p.smooth,hz,hg,ht',by omega⟩
  rw [← geometric_eq]
  exact p.absolute

#print axioms PointedPlane.expansion
#print axioms pointed_of_low
end
end Buchi.S4
