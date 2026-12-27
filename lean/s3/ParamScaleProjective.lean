import ParamScaleWindow

/-! Normalize each rational polynomial separately. The cleared substitution
matrix allows us to keep common factors in the two fractions, so no gcd
cancellation is necessary here. -/

open Polynomial Height IsLocalization
open scoped nonZeroDivisors
noncomputable section
namespace Buchi.S3.Param

structure ProjectiveBound (l : ℝ) (P : ℚ[X]) : Prop where
  ne : P ≠ 0
  degree : P.natDegree < polyD
  height : logHeight (fun i : Fin (P.natDegree+1) => P.coeff i.val) ≤ poulCost l

private theorem primitiveRep {P : ℚ[X]} (hp : P ≠ 0) :
    ∃ (Q : ℤ[X]) (c : ℚ), Q.IsPrimitive ∧ c ≠ 0 ∧ P = C c * Q.map (algebraMap ℤ ℚ) := by
  let T := integerNormalization ℤ⁰ P
  have ht : T ≠ 0 := mt (IsFractionRing.integerNormalization_eq_zero_iff.mp) hp
  obtain ⟨b,hb,(h : T.map _ = _)⟩ := integerNormalization_spec ℤ⁰ P
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hc : (T.content:ℚ) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.mp ht
  refine ⟨T.primPart,T.content / (b:ℚ),T.isPrimitive_primPart,div_ne_zero hc hb',?_⟩
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, eq_intCast] at h
  apply mul_left_cancel₀ (C_ne_zero.mpr hb')
  rw [← h, ← mul_assoc, ← _root_.map_mul, mul_div_cancel₀ _ hb']
  conv_lhs => rw [T.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, eq_intCast]

private theorem primGcd {Q : ℤ[X]} (hq : Q.IsPrimitive) :
    Finset.univ.gcd (Q.coeff ∘ (Fin.val : Fin (Q.natDegree+1) → ℕ)) = 1 := by
  have hf : Finset.univ.image (Fin.val : Fin (Q.natDegree+1) → ℕ) =
      Finset.range (Q.natDegree+1) := by
    ext i
    rw [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨j,_,hj⟩ => hj ▸ j.isLt, fun h => ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩⟩
  rw [← Finset.gcd_image, hf, ← content_eq_gcd_range_succ, hq.content_eq_one]

theorem ProjectiveBound.integral {P : ℚ[X]} {l : ℝ} (hp : ProjectiveBound l P) :
    ∃ (Q : ℤ[X]) (c : ℚ), PoulakisFactor l Q ∧ c ≠ 0 ∧ P = C c * Q.map (algebraMap ℤ ℚ) := by
  obtain ⟨Q,c,hq,hc,h⟩ := primitiveRep hp.ne
  have hd : P.natDegree = Q.natDegree := by
    rw [h, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc),
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
  let u : Fin (Q.natDegree+1) → ℤ := Q.coeff ∘ Fin.val
  have hv : (fun i : Fin (Q.natDegree+1) => P.coeff i.val) = c • (Int.cast ∘ u : _ → ℚ) := by
    funext i
    simp only [h, coeff_C_mul, coeff_map, eq_intCast, Pi.smul_apply, smul_eq_mul, u,
      Function.comp_apply]
  have hh := hp.height
  rw [hd,hv,logHeight_smul_eq_logHeight _ hc,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one (primGcd hq)] at hh
  have ht : (0:ℤ) < ⨆ i, |u i| :=
    lt_of_lt_of_le (abs_pos.mpr (leadingCoeff_ne_zero.mpr hq.ne_zero))
      (Finite.le_ciSup (fun i => |u i|) ⟨Q.natDegree, Nat.lt_succ_self _⟩)
  have hb := (Real.log_le_iff_le_exp (show (0:ℝ) < ((⨆ i, |u i| : ℤ) : ℝ) by
    exact_mod_cast ht)).mp hh
  refine ⟨Q,c,⟨Q,hq.ne_zero,hd.ge.trans hp.degree.le,dvd_refl _,?_⟩,hc,h⟩
  intro i
  by_cases hi : i < Q.natDegree+1
  · rw [← Int.cast_abs]
    exact (Int.cast_le.mpr (Finite.le_ciSup (fun j => |u j|) ⟨i,hi⟩)).trans hb
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

open Buchi.S4 AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
local notation "KA" => AlgebraicNumbers

variable {E : Type} [Field E] [Algebra KA E]
  {t z : E} {l : ℝ} {F : Binary} {v : Fin 2 → E}

def evalRat (t : E) (P : ℚ[X]) := aeval t (P.map (algebraMap ℚ KA))

def PoulakisCoordinate (l : ℝ) (t z : E) : Prop :=
  ∃ P Q : ℚ[X], ProjectiveBound l P ∧ ProjectiveBound l Q ∧
    evalRat t Q ≠ 0 ∧ z * evalRat t Q = evalRat t P

private theorem integralEval (t : E) (P : ℤ[X]) (c : ℚ) :
    evalRat t (C c * P.map (algebraMap ℤ ℚ)) =
    algebraMap KA E (algebraMap ℚ KA c) * aeval t P := by
  rw [evalRat, Polynomial.map_mul, map_C, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ KA,
    _root_.map_mul, aeval_C, ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm]

theorem PoulakisCoordinate.integral (h : PoulakisCoordinate l t z) :
    ∃ (p q : ℤ[X]) (x : ℚ), PoulakisFactor l p ∧ PoulakisFactor l q ∧ x ≠ 0 ∧
      aeval t q ≠ 0 ∧ z * aeval t q = algebraMap KA E (algebraMap ℚ KA x) * aeval t p := by
  obtain ⟨P,Q,hp,hq,hq₀,he⟩ := h
  obtain ⟨p,c,hp',hc,rfl⟩ := hp.integral
  obtain ⟨q,d,hq',hd,rfl⟩ := hq.integral
  rw [integralEval] at hq₀
  rw [integralEval, integralEval] at he
  obtain ⟨hd',hq₁⟩ := mul_ne_zero_iff.mp hq₀
  refine ⟨p,q,c/d,hp',hq',div_ne_zero hc hd,hq₁,?_⟩
  rw [map_div₀, map_div₀, div_mul_eq_mul_div, eq_div_iff hd', mul_assoc, mul_comm (aeval t q)]
  exact he

theorem normalizedGraph (ht : Transcendental KA t) (hv : Transcendental KA (v 0))
    (hf : MvPolynomial.aeval v (overKA F) = 0)
    (hx : PoulakisCoordinate l t (v 0)) (hy : PoulakisCoordinate l t (v 1)) :
    ∃ A x y, x ≠ 0 ∧ y ≠ 0 ∧ RawBound l A ∧ Graph A F x y t v := by
  obtain ⟨p,q,x,hp,hq,hx,hq₀,he⟩ := hx.integral
  obtain ⟨r,s,y,hr,hs,hy,hs₀,hf'⟩ := hy.integral
  exact ⟨⟨p,q,r,s⟩,x,y,hx,hy,⟨hp,hq,hr,hs⟩,ht,hv,hf,hq₀,hs₀,he,hf'⟩

#print axioms normalizedGraph
end Buchi.S3.Param
