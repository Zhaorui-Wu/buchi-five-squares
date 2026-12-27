import ParamPrimitive
import ParamPrimitivePoint

open Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {A : Fractions} {F W U V : Binary} {x y : ℚ} {a : ℕ}

theorem PrimitiveMap.positive (h : PrimitiveMap W U V t v) (hv : Transcendental KA (v 0))
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) : 0 < a := by
  by_contra! ha
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero ((affineDegree hW).trans ha))
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero ((affineDegree hU).trans ha))
  have hc' : c ≠ 0 := C_ne_zero.mp (hc.symm ▸ h.nonzero)
  have hc'' : algebraMap KA E (algebraMap ℤ KA c) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap KA E).injective).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ KA)).mpr hc')
  have e := h.fst
  rw [← hc, ← hb, aeval_C, aeval_C, IsScalarTower.algebraMap_apply ℤ KA E,
    IsScalarTower.algebraMap_apply ℤ KA E, ← eq_div_iff hc'', ← map_div₀] at e
  apply hv
  rw [e]
  exact isAlgebraic_algebraMap _

omit [Algebra KA E] in
theorem PrimitiveMap.noBasePoint (h : PrimitiveMap W U V t v)
    (ha : 0 < a) (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a)
    (hd : (affine W).natDegree = a ∨ (affine U).natDegree = a ∨ (affine V).natDegree = a)
    {K : Type*} [Field K] [CharZero K] (r s : K) (hrs : r ≠ 0 ∨ s ≠ 0)
    (hw : MvPolynomial.aeval ![r,s] W = 0)
    (hu : MvPolynomial.aeval ![r,s] U = 0) (hv : MvPolynomial.aeval ![r,s] V = 0) : False := by
  by_cases hs : s = 0
  · subst s
    have hr := hrs.resolve_right (not_not.mpr rfl)
    have hn (P : Binary) (hP : P.IsHomogeneous a) (he : MvPolynomial.aeval ![r,0] P = 0)
        (ht : (affine P).natDegree = a) : False := by
      have hp : affine P ≠ 0 := by
        intro hz
        rw [hz, natDegree_zero] at ht
        omega
      rw [← back hP, evalInfinityChart] at he
      have hc : (affine P).coeff a ≠ 0 := ht ▸
        (mt leadingCoeff_eq_zero.mp hp : (affine P).coeff (affine P).natDegree ≠ 0)
      exact mul_ne_zero (by exact_mod_cast hc) (pow_ne_zero _ hr) he
    rcases hd with hd|hd|hd
    · exact hn W hW hw hd
    · exact hn U hU hu hd
    · exact hn V hV hv hd
  rw [← back hW, evalFiniteChart (affineDegree hW) _ _ hs] at hw
  rw [← back hU, evalFiniteChart (affineDegree hU) _ _ hs] at hu
  rw [← back hV, evalFiniteChart (affineDegree hV) _ _ hs] at hv
  exact noAffineBasePoint h.nonzero h.prim (r/s)
    ((mul_eq_zero.mp hw).resolve_right (pow_ne_zero _ hs))
    ((mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ hs))
    ((mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hs))

/-- Unconditional construction from the rational function graph, with
the base-point test carried out on the entire geometric projective line. -/
theorem Graph.projective (hg : Graph A F x y t v) :
    ∃ (a : ℕ) (W U V : Binary), PrimitiveMap W U V t v ∧ 0 < a ∧
      W.IsHomogeneous a ∧ U.IsHomogeneous a ∧ V.IsHomogeneous a ∧
      ∀ r s : KA, r ≠ 0 ∨ s ≠ 0 → MvPolynomial.aeval ![r,s] W = 0 →
        MvPolynomial.aeval ![r,s] U ≠ 0 ∨ MvPolynomial.aeval ![r,s] V ≠ 0 := by
  obtain ⟨a,W,U,V,h,hW,hU,hV,hd⟩ := hg.primitive
  have ha := h.positive hg.2.1 hW hU
  refine ⟨a,W,U,V,h,ha,hW,hU,hV,?_⟩
  intro r s hrs hw
  by_contra! he
  exact h.noBasePoint ha hW hU hV hd r s hrs hw he.1 he.2

#print axioms Graph.projective

end Buchi.S3.Param
