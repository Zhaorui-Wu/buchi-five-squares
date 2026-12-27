import ParamPrimitiveProjective
import ParamPrimitiveLift

open Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {A : Fractions} {F W U V : Binary} {x y : ℚ} {a : ℕ}

omit [Algebra KA E] in
private theorem chartEval {P : Binary} (hp : P.IsHomogeneous a) (t : E) :
    MvPolynomial.aeval ![t,1] P = aeval t (affine P) := by
  have e := aeval_homogenize_of_eq_one (affineDegree hp) ![t,1] rfl
  rw [back hp] at e
  exact e

theorem PrimitiveMap.curve (h : PrimitiveMap W U V t v)
    (ht : Transcendental KA t) (hf : MvPolynomial.aeval v (overKA F) = 0)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    planeLift F W U V = 0 := by
  have hl := planeLift_homogeneous F hW hU hV
  have hz := planeLift_eval F W U V ![t,1] v
    (by rw [chartEval hW, chartEval hU, h.fst])
    (by rw [chartEval hW, chartEval hV, h.snd])
  rw [overKA, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq ℤ KA E, ← MvPolynomial.aeval_def] at hf
  rw [chartEval hl, hf, zero_mul] at hz
  have he : affine (planeLift F W U V) = 0 := by
    apply Polynomial.map_injective (algebraMap ℤ KA) (FaithfulSMul.algebraMap_injective ℤ KA)
    apply transcendental_iff_injective.mp ht
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm,
      ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm, hz, map_zero]
  rw [← back hl, he, homogenize_zero]

theorem PrimitiveMap.degree_le (h : PrimitiveMap W U V t v)
    (ht : Transcendental KA t) (hw : (affine W).natDegree = a)
    (hc : ∀ z : KA, aeval z (affine W) = 0 → aeval z (affine U) ≠ 0)
    {p q : KA[X]} (hq : q ≠ 0) (he : v 0 * aeval t q = aeval t p) :
    a ≤ q.natDegree := by
  let w := (affine W).map (algebraMap ℤ KA)
  let u := (affine U).map (algebraMap ℤ KA)
  have hu : IsCoprime w u := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := KA) (K := KA) w u]
    intro z
    simp only [w, u, ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA KA).symm]
    exact or_iff_not_imp_left.mpr (fun hw => hc z (not_not.mp hw))
  have hd : w ∣ q * u := by
    refine ⟨p, ?_⟩
    apply transcendental_iff_injective.mp ht
    simp only [w, u, _root_.map_mul,
      ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm, ← he, ← h.fst]
    ring
  have d := natDegree_le_of_dvd (hu.dvd_of_dvd_mul_right hd) hq
  simpa only [w, natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ KA), hw]
    using d

end Buchi.S3.Param
