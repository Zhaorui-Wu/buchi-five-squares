import TraceRankRegular

open AlgebraicFunctionFields.V IntermediateField Polynomial
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {k F : Type} [Field k] [Field F] [Algebra k F] {a f : F} {r : ℕ}

/-- If X^(-r) p(X) is polynomial in X⁻¹, then deg p ≤ r. -/
theorem degreeFromInverse (ht : Transcendental k a) (p q : Polynomial k)
    (he : a⁻¹^r * aeval a p = aeval a⁻¹ q) : p.natDegree ≤ r := by
  let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ht.ne_zero)
  have hr : aeval a (reflect q.natDegree q) * (a⁻¹)^q.natDegree = aeval a⁻¹ q := by
    have hr := eval₂_reflect_mul_pow (algebraMap k F) a⁻¹ q.natDegree q le_rfl
    rw [invOf_eq_inv,inv_inv] at hr
    exact hr
  have hs : p * X^q.natDegree = X^r * reflect q.natDegree q := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,map_mul,map_pow,map_pow,aeval_X]
    apply (mul_right_cancel₀ (pow_ne_zero q.natDegree (inv_ne_zero ht.ne_zero)))
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ ht.ne_zero,one_pow,mul_one,
      mul_assoc,hr,← he,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ ht.ne_zero,one_pow,one_mul]
  by_cases hp : p = 0
  · simp [hp]
  have hu := natDegree_mul_le_of_le (show ((X:Polynomial k)^r).natDegree ≤ r from
    (natDegree_X_pow _).le) (show (reflect q.natDegree q).natDegree ≤ q.natDegree from
      natDegree_reflect_le.trans (max_le le_rfl le_rfl))
  rw [← hs,natDegree_mul hp (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hu
  exact Nat.le_of_add_le_add_right hu

def traceValue (L : IntermediateField k F) (f : F) : F :=
  algebraMap L F (Algebra.trace L F f)

theorem tracePolynomial (ht : Transcendental k a) [FiniteDimensional k⟮a⟯ F]
    (hf : IntegralAt k a f) :
    ∃ p : Polynomial k, aeval a p = traceValue k⟮a⟯ f := by
  obtain ⟨_,_,_,_,hev⟩ := algebraMapEqAeval_3 ht
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_trace (L := k⟮a⟯) (hf _ hev))
  refine ⟨p,?_⟩
  rw [← hev,IsScalarTower.algebraMap_apply (Polynomial k) k⟮a⟯ F,hp]
  rfl

theorem traceBound (ht : Transcendental k a) [FiniteDimensional k⟮a⟯ F]
    (hf : IntegralAt k a f) (hi : IntegralAt k a⁻¹ (a⁻¹^r*f)) :
    ∃ p : Polynomial k, p.natDegree ≤ r ∧ aeval a p = traceValue k⟮a⟯ f := by
  obtain ⟨p,hp⟩ := tracePolynomial ht hf
  have : FiniteDimensional k⟮a⁻¹⟯ F := by rw [invAdjoin]; infer_instance
  obtain ⟨q,hq⟩ := tracePolynomial (invTranscendental ht) hi
  refine ⟨p,degreeFromInverse ht p q ?_,hp⟩
  rw [hp,hq,invAdjoin]
  let b : k⟮a⟯ := (AdjoinSimple.gen k a)⁻¹ ^ r
  have hb : algebraMap k⟮a⟯ F b = a⁻¹^r := by simp [b]
  unfold traceValue
  rw [← hb,← Algebra.smul_def b f,map_smul,smul_eq_mul,map_mul]

#print axioms traceBound
end Buchi.S4.Window.NF.RR
