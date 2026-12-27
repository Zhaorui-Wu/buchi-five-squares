import ProjectReduction
import GenusBridge

open IntermediateField AlgebraicFunctionFields.V Module MvPolynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
namespace Buchi.S4
noncomputable section
local notation "AA" => AlgebraicNumbers
local notation "Plane" => MvPolynomial (Fin 2) ℤ
variable {D : Type} [Field D] [Algebra AA D] {u v : D} {P : Plane}

/- Change constants to the algebraic closure of the rationals. -/
open Polynomial in
theorem planeFinite (ht : Transcendental ℤ u) (hp : P ≠ 0)
    (hz : MvPolynomial.aeval ![u,v] P = 0) (hg : AA⟮u,v⟯ = ⊤) :
    submoduleInProof_4 AA D := by
  obtain ⟨p,hp',_,hv,hc⟩ := S2.projectBaseRelation hp ht hz
  have hl : p ∈ lifts (algebraMap AA⟮u⟯ D) := by
    apply (lifts_iff_coeff_lifts p).mpr
    intro i
    obtain ⟨q,hq⟩ := hc i
    let w : AA⟮u⟯ := AdjoinSimple.gen AA u
    exact ⟨Polynomial.aeval w q,(aeval_algebraMap_apply D w q).symm.trans hq⟩
  obtain ⟨g,he,_⟩ := exists_natDegree_eq_of_mem_lifts hl
  have hi : IsIntegral AA⟮u⟯ v := by
    rw [← he,Polynomial.eval_map] at hv
    exact IsAlgebraic.isIntegral ⟨g,fun e => hp' (by rw [← he,e,Polynomial.map_zero]),hv⟩
  have htop : AA⟮u⟯⟮v⟯ = ⊤ := by
    rw [← adjoin_simple_adjoin_simple] at hg
    exact top_unique fun x _ => show x ∈ (AA⟮u⟯⟮v⟯.restrictScalars AA) from by rw [hg]; trivial
  have hfin := adjoin.finiteDimensional hi
  rw [htop] at hfin
  let : CharZero D := charZero_of_injective_algebraMap (algebraMap AA D).injective
  have hq : Transcendental ℚ u := fun h => ht ((IsFractionRing.isAlgebraic_iff ℤ ℚ D).mpr h)
  have ht' : Transcendental AA u := hq.extendScalars AA
  exact ⟨u,ht',Module.Finite.of_surjective (topEquiv (F := AA⟮u⟯) (E := D)).toLinearMap
    topEquiv.surjective⟩

#print axioms planeFinite
end
end Buchi.S4
