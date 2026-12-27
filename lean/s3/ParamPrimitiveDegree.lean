import ParamPrimitiveCurve
import ParamPrimitiveScale

open MvPolynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open scoped Polynomial
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {A : Fractions} {F W U V : Binary} {x y : ℚ} {a : ℕ}

/-- Every pole of the parametrization determines a point on the leading
form of the original equation; the point is on neither coordinate axis. -/
def GeometricPoles (F W U V : Binary) : Prop :=
  ∀ r s : KA, r ≠ 0 ∨ s ≠ 0 → aeval ![r,s] W = 0 →
    aeval ![r,s] U ≠ 0 ∧ aeval ![r,s] V ≠ 0 ∧
    aeval ![aeval ![r,s] U, aeval ![r,s] V] (homogeneousComponent F.totalDegree F) = 0

theorem geometricPoles_of_free (hinf : NoRationalInfinity F)
    (hf : planeLift F W U V = 0)
    (hn : ∀ r s : KA, r ≠ 0 ∨ s ≠ 0 → aeval ![r,s] W = 0 →
      aeval ![r,s] U ≠ 0 ∨ aeval ![r,s] V ≠ 0) : GeometricPoles F W U V := by
  intro r s hrs hw
  have he := (planeLift_pole F W U V ![r,s] hw).symm
  rw [hf, map_zero] at he
  have exclude (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) (z : KA) (hz : z ≠ 0) :
      aeval ![(x:KA)*z,(y:KA)*z] (homogeneousComponent F.totalDegree F) ≠ 0 := by
    erw [integralDirection (homogeneousComponent_isHomogeneous F.totalDegree F) x y z]
    exact mul_ne_zero (by exact_mod_cast hinf x y hxy) (pow_ne_zero _ hz)
  have h := hn r s hrs hw
  refine ⟨fun hu => ?_, fun hv => ?_, he⟩
  · apply exclude 0 1 (.inr one_ne_zero) _ (h.resolve_left (not_not.mpr hu))
    erw [hu] at he
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul]
    exact he
  · apply exclude 1 0 (.inl one_ne_zero) _ (h.resolve_right (not_not.mpr hv))
    erw [hv] at he
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul]
    exact he

private theorem evalInts (P : Binary) (r s : ℤ) :
    aeval ![(r:KA),(s:KA)] P = (eval ![r,s] P:KA) := by
  change _ = algebraMap ℤ KA (eval ![r,s] P)
  rw [aeval_def, eval₂_comp, show algebraMap ℤ KA ∘ ![r,s] = ![(r:KA),(s:KA)]
    by funext i; fin_cases i <;> simp]

theorem GeometricPoles.noRational (hp : GeometricPoles F W U V)
    (hinf : NoRationalInfinity F) (r s : ℤ) (hrs : r ≠ 0 ∨ s ≠ 0) :
    eval ![r,s] W ≠ 0 := by
  intro hw
  obtain ⟨hu,_,he⟩ := hp r s (by exact_mod_cast hrs) (by rw [evalInts, hw, Int.cast_zero])
  rw [evalInts] at hu
  rw [evalInts, evalInts, evalInts] at he
  exact hinf _ _ (.inl (by exact_mod_cast hu)) (by exact_mod_cast he)

theorem GeometricPoles.degree (hp : GeometricPoles F W U V)
    (hinf : NoRationalInfinity F) (hW : W.IsHomogeneous a) : (affine W).natDegree = a := by
  have hw := hp.noRational hinf 1 0 (.inl one_ne_zero)
  rw [atInfinity hW] at hw
  exact (affineDegree hW).antisymm (Polynomial.le_natDegree_of_ne_zero hw)

theorem GeometricPoles.affine (hp : GeometricPoles F W U V)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (z : KA)
    (hz : Polynomial.aeval z (affine W) = 0) : Polynomial.aeval z (affine U) ≠ 0 := by
  have hw := Polynomial.aeval_homogenize_of_eq_one (affineDegree hW) ![z,1] rfl
  have hu := Polynomial.aeval_homogenize_of_eq_one (affineDegree hU) ![z,1] rfl
  rw [back hW] at hw
  rw [back hU] at hu
  exact fun he => (hp z 1 (.inr one_ne_zero) (hw.trans hz)).1 (hu.trans he)

theorem Graph.degreeBound (hg : Graph A F x y t v)
    (hinf : NoRationalInfinity F) {p q : KA[X]} (hq : q ≠ 0)
    (he : v 0 * Polynomial.aeval t q = Polynomial.aeval t p) :
    ∃ (a : ℕ) (W U V : Binary), PrimitiveMap W U V t v ∧ 0 < a ∧ a ≤ q.natDegree ∧
      W.IsHomogeneous a ∧ U.IsHomogeneous a ∧ V.IsHomogeneous a ∧ GeometricPoles F W U V := by
  obtain ⟨a,W,U,V,h,ha,hW,hU,hV,hn⟩ := hg.projective
  have hp := geometricPoles_of_free hinf (h.curve hg.1 hg.2.2.1 hW hU hV) hn
  exact ⟨a,W,U,V,h,ha,h.degree_le hg.1 (hp.degree hinf hW) (hp.affine hW hU) hq he,
    hW,hU,hV,hp⟩

#print axioms Graph.degreeBound
end Buchi.S3.Param
