import ParamScaleProjective

/-! Recover the three integral divisibilities from a globally primitive
triple representing the same point of the function field. -/

open Polynomial Buchi.S4 Buchi.S4.Window AlgebraicFunctionFields.V
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {W U V F : Binary} {E : Type} [Field E] [Algebra KA E] {t : E} {v : Fin 2 → E}

structure PrimitiveMap (W U V : Binary) (t : E) (v : Fin 2 → E) : Prop where
  prim : ∀ d : ℤ[X], d ∣ affine W → d ∣ affine U → d ∣ affine V → IsUnit d
  nonzero : affine W ≠ 0
  fst : v 0 * aeval t (affine W) = aeval t (affine U)
  snd : v 1 * aeval t (affine W) = aeval t (affine V)

private theorem cross {z : E} {x : ℚ} {p q w u : ℤ[X]} (ht : Transcendental KA t)
    (he : z * aeval t q = algebraMap KA E (algebraMap ℚ KA x) * aeval t p)
    (hv : z * aeval t w = aeval t u) :
    C (x.den:ℤ) * q * u = w * (C x.num * p) := by
  have hs : algebraMap KA E (algebraMap ℚ KA x) * algebraMap ℤ E (x.den:ℤ) =
      algebraMap ℤ E x.num := by
    have h : x * (x.den:ℚ) = x.num :=
      (eq_div_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x).symm
    simpa only [map_mul, map_intCast, map_natCast, eq_intCast, Int.cast_natCast] using
      congrArg (fun a : ℚ => algebraMap KA E (algebraMap ℚ KA a)) h
  apply Polynomial.map_injective (algebraMap ℤ KA) (FaithfulSMul.algebraMap_injective ℤ KA)
  apply transcendental_iff_injective.mp ht
  rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm,
    ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ KA E).symm]
  simp only [_root_.map_mul, aeval_C, ← hv, ← hs]
  linear_combination (algebraMap ℤ E (x.den:ℤ) * aeval t w) * he

private theorem commonDivisor {w u v d a b : ℤ[X]} (hw : w ≠ 0)
    (hp : ∀ c : ℤ[X], c ∣ w → c ∣ u → c ∣ v → IsUnit c)
    (hu : d * u = w * a) (hv : d * v = w * b) : w ∣ d ∧ u ∣ a ∧ v ∣ b := by
  let : NormalizedGCDMonoid ℤ[X] := Classical.choice inferInstance
  have hr : IsRelPrime w (gcd u v) := by
    intro c hc h
    exact hp c hc (h.trans (gcd_dvd_left _ _)) (h.trans (gcd_dvd_right _ _))
  have hd : w ∣ d := hr.dvd_of_dvd_mul_right <|
    (dvd_gcd (show w ∣ d * u from ⟨a,hu⟩) (show w ∣ d * v from ⟨b,hv⟩)).trans
      (gcd_mul_left' d u v).dvd
  obtain ⟨k,rfl⟩ := hd
  rw [mul_assoc] at hu hv
  exact ⟨dvd_mul_right ..,⟨k,(mul_left_cancel₀ hw hu).symm.trans (mul_comm ..)⟩,
    ⟨k,(mul_left_cancel₀ hw hv).symm.trans (mul_comm ..)⟩⟩

theorem PrimitiveMap.cleared (h : PrimitiveMap W U V t v)
    {A : Fractions} {x y : ℚ} (hg : Graph A F x y t v) : Cleared A x y W U V := by
  obtain ⟨ht,_,_,_,_,hx,hy⟩ := hg
  suffices affine W ∣ C (x.den:ℤ) * C (y.den:ℤ) * (A.q*A.s) ∧
      affine U ∣ C x.num * C (y.den:ℤ) * (A.p*A.s) ∧
      affine V ∣ C (x.den:ℤ) * C y.num * (A.q*A.r) from ⟨this.1,this.2.1,this.2.2⟩
  apply commonDivisor h.nonzero h.prim
  · linear_combination (C (y.den:ℤ) * A.s) * (cross ht hx h.fst)
  · linear_combination (C (x.den:ℤ) * A.q) * (cross ht hy h.snd)

variable {l : ℝ} {a : ℕ} {x z : ℤ}

/-- The projective heights of the four rational polynomials suffice.
No height data for the chosen primitive triple enter the hypotheses. -/
theorem poulakisHeights [submoduleInProof_4 KA E]
    (hl : 1 ≤ l) (hi : Irreducible (overKA F)) (hn : F.totalDegree ≤ B)
    (hc : coeffLogSup F ≤ l) (hinf : NoRationalInfinity F)
    (he : MvPolynomial.eval ![x,z] F = 0) (hz : z ≠ 0)
    (ht : Transcendental KA t) (hv : Transcendental KA (v 0))
    (hf : MvPolynomial.aeval v (overKA F) = 0)
    (hp : PoulakisCoordinate l t (v 0)) (hq : PoulakisCoordinate l t (v 1))
    (h : PrimitiveMap W U V t v) (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a)
    (hV : V.IsHomogeneous a) :
    coeffLogSup W ≤ (B:ℝ)^47*l ∧ coeffLogSup U ≤ (B:ℝ)^47*l ∧
    coeffLogSup V ≤ (B:ℝ)^47*l := by
  obtain ⟨A,c,d,hc',hd',hr,hg⟩ := normalizedGraph ht hv hf hp hq
  exact parameterHeights hl hi hn hc hinf he hz hc' hd' hr hg (h.cleared hg) hW hU hV

theorem poulakisWindow (abc : AbcInequalityRationals.Statement) (mit : MordellPlaneCurves.Statement)
    {H : ℕ} {r s : ℤ} {u : Fin 2 → RatFunc KA}
    (hi : Irreducible (overKA F)) (hn : F.totalDegree ≤ B)
    (hc : coeffLogSup F ≤ L (Real.log H)) (hinf : NoRationalInfinity F)
    (he : MvPolynomial.eval ![x,z] F = 0)
    (hv : Transcendental KA (u 0)) (hf : MvPolynomial.aeval u (overKA F) = 0)
    (hp : PoulakisCoordinate (L (Real.log H)) RatFunc.X (u 0))
    (hq : PoulakisCoordinate (L (Real.log H)) RatFunc.X (u 1))
    (h : PrimitiveMap W U V RatFunc.X u) (hW : W.IsHomogeneous F.totalDegree)
    (hU : U.IsHomogeneous F.totalDegree) (hV : V.IsHomogeneous F.totalDegree)
    (hb : SeparatedOrbit W U V) (hrs : IsCoprime r s)
    (h0 : MvPolynomial.eval ![r,s] W ≠ 0)
    (hx : x * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] U)
    (hz : z * MvPolynomial.eval ![r,s] W = MvPolynomial.eval ![r,s] V)
    (hH : (H:ℤ) ≤ z) : H < tower 216 := by
  obtain ⟨A,c,d,hc',hd',hr,hg⟩ := normalizedGraph RatFunc.transcendental_X hv hf hp hq
  exact scaleWindow abc mit hi hn hc hinf he hc' hd' hr hg (h.cleared hg)
    hW hU hV hb hrs h0 hx hz hH

#print axioms poulakisHeights
#print axioms poulakisWindow
end Buchi.S3.Param
