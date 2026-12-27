import ParamPrimitivePoulakis
import ParamPrimitiveLaurent

open IntermediateField Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {F W U V : Binary} {a : ℕ} {x z : ℤ}

private theorem specialize (σ : E →ₐ[KA] LaurentSeries KA)
    (ht : (σ t).order < 0) {u : E} (ho : 0 ≤ (σ u).order)
    (hx : (σ u).coeff 0 = (x:KA))
    (hd : (affine W).natDegree = a) (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a)
    (hw : affine W ≠ 0) (he : u * aeval t (affine W) = aeval t (affine U)) :
    x * MvPolynomial.eval ![1,0] W = MvPolynomial.eval ![1,0] U := by
  have hi := FaithfulSMul.algebraMap_injective ℤ KA
  have e := congrArg σ he
  rw [map_mul, aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm,
    aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm (affine U),
    ← aeval_algHom_apply, ← aeval_algHom_apply] at e
  have h := pole_value ht ho ((Polynomial.map_eq_zero_iff hi).not.mpr hw)
    (by rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi, hd]
        exact affineDegree hU) e
  rw [natDegree_map_eq_of_injective hi, hd, hx, coeff_map, coeff_map, eq_intCast, eq_intCast] at h
  rw [atInfinity hW, atInfinity hU]
  exact_mod_cast h

theorem PrimitiveMap.atPole (h : PrimitiveMap W U V t v)
    (σ : E →ₐ[KA] LaurentSeries KA)
    (ht : (σ t).order < 0) (ho : ∀ i, 0 ≤ (σ (v i)).order)
    (hx : (σ (v 0)).coeff 0 = (x:KA)) (hz : (σ (v 1)).coeff 0 = (z:KA))
    (hinf : NoRationalInfinity F) (hp : GeometricPoles F W U V)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    MvPolynomial.eval ![1,0] W ≠ 0 ∧
    x * MvPolynomial.eval ![1,0] W = MvPolynomial.eval ![1,0] U ∧
    z * MvPolynomial.eval ![1,0] W = MvPolynomial.eval ![1,0] V := by
  have hd := hp.degree hinf hW
  exact ⟨hp.noRational hinf 1 0 (.inl one_ne_zero),
    specialize σ ht (ho 0) hx hd hW hU h.nonzero h.fst,
    specialize σ ht (ho 1) hz hd hW hV h.nonzero h.snd⟩

#print axioms PrimitiveMap.atPole
end Buchi.S3.Param
