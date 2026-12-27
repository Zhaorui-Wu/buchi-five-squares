import ParamPrimitiveReturn
import ParamPrimitiveRegular

open IntermediateField Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {F W U V : Binary} {a : ℕ} {x z r s : ℤ}

private theorem evalFinite {P : Binary} (hp : P.IsHomogeneous a) (r s : ℤ) (hs : s ≠ 0) :
    aeval ((r:KA)/s) (affine P) * (s:KA)^a = (MvPolynomial.eval ![r,s] P:KA) := by
  erw [← evalFiniteChart (affineDegree hp) (r:KA) (s:KA) (by exact_mod_cast hs), back hp]
  have h := integralDirection hp r s (1:KA)
  simp only [mul_one, one_pow] at h
  exact h

private theorem regularCoord (σ : E →ₐ[KA] LaurentSeries KA)
    (ht : 0 ≤ (σ t).order) {u : E} (ho : 0 ≤ (σ u).order)
    (hx : (σ u).coeff 0 = (x:KA)) (hs : s ≠ 0) (hr : (σ t).coeff 0 = (r:KA)/s)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a)
    (he : u * aeval t (affine W) = aeval t (affine U)) :
    x * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] U := by
  have e := congrArg σ he
  rw [map_mul, aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm,
    aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm (affine U),
    ← aeval_algHom_apply, ← aeval_algHom_apply] at e
  have h := regular_value ht ho e
  rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA KA).symm,
    ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA KA).symm, hx, hr] at h
  have hh := congrArg (fun d : KA => d * (s:KA)^a) h
  erw [mul_assoc, evalFinite hW r s hs, evalFinite hU r s hs] at hh
  exact_mod_cast hh

/-- A rational place specializes the parametrization to coprime integer
coordinates. No assumption that the final parameter was normalized at the place. -/
theorem PrimitiveMap.specialize (h : PrimitiveMap W U V t v)
    (σ : E →ₐ[KA] LaurentSeries KA)
    (hrat : 0 ≤ (σ t).order → ∃ q : ℚ, algebraMap ℚ KA q = (σ t).coeff 0)
    (ho : ∀ i, 0 ≤ (σ (v i)).order)
    (hx : (σ (v 0)).coeff 0 = (x:KA)) (hz : (σ (v 1)).coeff 0 = (z:KA))
    (hinf : NoRationalInfinity F) (hp : GeometricPoles F W U V)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    ∃ r s : ℤ, IsCoprime r s ∧ MvPolynomial.eval ![r,s] W ≠ 0 ∧
      x * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] U ∧
      z * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] V := by
  rcases lt_or_ge (σ t).order 0 with ht|ht
  · exact ⟨1,0,⟨1,0,by simp⟩,h.atPole σ ht ho hx hz hinf hp hW hU hV⟩
  obtain ⟨q,hq⟩ := hrat ht
  have hs : (q.den:ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hr : (σ t).coeff 0 = (q.num:KA)/(q.den:ℤ) := by
    rw [← hq, Int.cast_natCast]
    simpa only [map_div₀, map_intCast, map_natCast] using
      congrArg (algebraMap ℚ KA) (Rat.num_div_den q).symm
  exact ⟨q.num,q.den,q.isCoprime_num_den,hp.noRational hinf _ _ (.inr hs),
    regularCoord σ ht (ho 0) hx hs hr hW hU h.fst,
    regularCoord σ ht (ho 1) hz hs hr hW hV h.snd⟩

#print axioms PrimitiveMap.specialize
end Buchi.S3.Param
