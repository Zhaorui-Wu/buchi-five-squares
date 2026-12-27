import ParamPrimitiveWindow

/-! Use the original leading form as the sole input about the poles.
In particular the orbit selector may be instantiated at (F_top, X₀, X₁)
before any parametrization is chosen. -/

open IntermediateField MvPolynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
local notation "KA" => AlgebraicNumbers
namespace Buchi.S3.Param

variable {F W U V : Binary}

def PlaneOrbit (F : Binary) : Prop :=
  SeparatedOrbit (homogeneousComponent F.totalDegree F) (X 0) (X 1)

theorem PlaneOrbit.noRational (h : PlaneOrbit F) : NoRationalInfinity F := by
  intro x y hn he
  have hz := integralDirection (homogeneousComponent_isHomogeneous F.totalDegree F) x y (1:KA)
  simp only [he,Int.cast_zero,mul_one,zero_mul] at hz
  have hd := SeparatedOrbit.boundary h x y (by exact_mod_cast hn) hz
  simp only [aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hr : (x:KA)/(y:KA) = algebraMap ℚ KA ((x:ℚ)/(y:ℚ)) := by
    rw [map_div₀, map_intCast, map_intCast]
  rw [hr, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hd
  omega

theorem PlaneOrbit.pullback (h : PlaneOrbit F)
    (hp : GeometricPoles F W U V) : SeparatedOrbit W U V := by
  obtain ⟨z,y,hn,hy,hs,hc,ho⟩ := h
  refine ⟨z,y,hn,hy,hs,hc,?_⟩
  intro r s hrs hw
  obtain ⟨hu,_,he⟩ := hp r s hrs hw
  obtain ⟨σ,hσ⟩ := ho _ _ (.inl hu) he
  refine ⟨σ,?_⟩
  rw [aeval_X, aeval_X] at hσ
  exact hσ

end Buchi.S3.Param

open Buchi.S3.Param
namespace Buchi.S4

variable {E : Type} [Field E] [Algebra KA E] [submoduleInProof_4 KA E]
  {t u v : E} {F : Binary} {x z : ℤ} {H : ℕ}

theorem PointedPlane.poulakisOrbitWindow (h : PointedPlane F x z u v)
    (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    (hn : F.totalDegree ≤ B) (hc : coeffLogSup F ≤ L (Real.log H))
    (horbit : PlaneOrbit F)
    (ht : Transcendental KA t) (htop : KA⟮t⟯ = ⊤)
    (hp : PoulakisCoordinate (L (Real.log H)) t u)
    (hq : PoulakisCoordinate (L (Real.log H)) t v)
    (hH : (H:ℤ) ≤ z) : H < tower 216 :=
  h.poulakisGermWindow abc mit hn hc horbit.noRational ht htop hp hq
    (fun _ _ _ => horbit.pullback) hH

#print axioms PointedPlane.poulakisOrbitWindow
end Buchi.S4
