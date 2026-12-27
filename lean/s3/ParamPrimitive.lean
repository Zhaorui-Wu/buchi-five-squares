import ParamPrimitiveCore
import ParamScalePrimitive

/-! Build a primitive integral parametrization from the two rational
coordinate functions. No degree equality or birationality is assumed. -/

open Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}
  {A : Fractions} {F : Binary} {x y : ℚ}

private theorem clearCoord {p q : ℤ[X]} {z : E}
    (hq : aeval t q ≠ 0)
    (he : z * aeval t q = algebraMap KA E (algebraMap ℚ KA x) * aeval t p) :
    aeval t (C (x.den:ℤ) * q) ≠ 0 ∧
    z * aeval t (C (x.den:ℤ) * q) = aeval t (C x.num * p) := by
  have hs : algebraMap KA E (algebraMap ℚ KA x) * algebraMap ℤ E (x.den:ℤ) =
      algebraMap ℤ E x.num := by
    have h : x * (x.den:ℚ) = x.num :=
      (eq_div_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x).symm
    simpa only [map_mul, map_intCast, map_natCast, eq_intCast, Int.cast_natCast] using
      congrArg (fun a : ℚ => algebraMap KA E (algebraMap ℚ KA a)) h
  simp only [_root_.map_mul, aeval_C]
  refine ⟨mul_ne_zero ?_ hq, ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℤ KA E, map_ne_zero_iff _ (algebraMap KA E).injective,
      eq_intCast, Int.cast_natCast]
    exact_mod_cast x.den_ne_zero
  rw [mul_left_comm, he, ← hs]
  ring

theorem Graph.primitive (hg : Graph A F x y t v) :
    ∃ (a : ℕ) (W U V : Binary), PrimitiveMap W U V t v ∧ W.IsHomogeneous a ∧
      U.IsHomogeneous a ∧ V.IsHomogeneous a ∧
      ((affine W).natDegree = a ∨ (affine U).natDegree = a ∨ (affine V).natDegree = a) := by
  obtain ⟨_, _, _, hq, hs, hx, hy⟩ := hg
  obtain ⟨hq', hx'⟩ := clearCoord hq hx
  obtain ⟨hs', hy'⟩ := clearCoord hs hy
  let Q := C (x.den:ℤ) * A.q
  let S := C (y.den:ℤ) * A.s
  have hw : aeval t (Q*S) ≠ 0 := by rw [_root_.map_mul]; exact mul_ne_zero hq' hs'
  have hu : v 0 * aeval t (Q*S) = aeval t (C x.num * A.p * S) := by
    rw [_root_.map_mul, ← mul_assoc, hx', _root_.map_mul (aeval t) _ S]
  have hv : v 1 * aeval t (Q*S) = aeval t (C y.num * A.r * Q) := by
    rw [mul_comm Q S, _root_.map_mul, ← mul_assoc, hy', _root_.map_mul (aeval t) _ Q]
  obtain ⟨_, w, u, r, _, _, _, hp, hw₀, hu₀, hv₀⟩ := reduceTriple hw hu hv
  have hn : w ≠ 0 := by rintro he; exact hw₀ (he ▸ map_zero _)
  obtain ⟨a, ha, hb, hc, htop⟩ := actualTripleDegree u r hn
  refine ⟨a, w.homogenize a, u.homogenize a, r.homogenize a, ?_,
    isHomogeneous_homogenize w, isHomogeneous_homogenize u, isHomogeneous_homogenize r, ?_⟩
  · constructor <;> simp only [affine, aeval_homogenize_X_one _ ha,
      aeval_homogenize_X_one _ hb, aeval_homogenize_X_one _ hc]
    · exact hp
    · exact hn
    · exact hu₀
    · exact hv₀
  · simp only [affine, aeval_homogenize_X_one _ ha,
      aeval_homogenize_X_one _ hb, aeval_homogenize_X_one _ hc]
    rcases htop with h|h|h
    · exact .inl (ha.antisymm (le_natDegree_of_ne_zero h))
    · exact .inr (.inl (hb.antisymm (le_natDegree_of_ne_zero h)))
    · exact .inr (.inr (hc.antisymm (le_natDegree_of_ne_zero h)))

#print axioms Graph.primitive
end Buchi.S3.Param
