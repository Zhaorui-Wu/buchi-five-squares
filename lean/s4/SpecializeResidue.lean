import PrimitiveMonic
open AlgebraicFunctionFields.V MvPolynomial
open scoped WithZero
noncomputable section
namespace Buchi.S4
variable {k F Ω : Type} [Field k] [Field F] [Algebra k F]
  [Field Ω] [Algebra k Ω] {a z : F} {x y : Ω} {n : ℕ}

/-- Transport the equation before specializing it, so there is no choice of
a residue-field embedding or branch of the cover in the height estimate. -/
theorem mapMonicEquation (φ : F →ₐ[k] Ω) (p : Fin n → Polynomial k)
    (he : z^n + ∑ j : Fin n, Polynomial.aeval a (p j) * z^j.val = 0) :
    φ z ^ n + ∑ j : Fin n, Polynomial.aeval (φ a) (p j) * (φ z)^j.val = 0 := by
  simpa only [map_add,map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_eq_sum_range,
    Algebra.smul_def,AlgHom.commutes] using congrArg φ he

/-- Monicity suffices at every finite fiber, even when the degree of a
coefficient in the base variable exceeds the degree in the ordinate. -/
theorem finiteRootRegular (P : valuationSubringInProof k Ω) (hx : P.1 x ≤ 1)
    (p : Fin n → Polynomial k)
    (he : y^n + ∑ j : Fin n, Polynomial.aeval x (p j) * y^j.val = 0) :
    P.1 y ≤ 1 := by
  by_contra! hy
  have ht : P.1 (∑ j : Fin n, Polynomial.aeval x (p j) * y^j.val) < P.1 y ^ n := by
    apply P.1.map_sum_lt' (pow_pos (zero_lt_one.trans hy) n)
    intro j _
    have h := polynomialValuationBound P x (p j) le_rfl
    rw [max_eq_right hx,one_pow] at h
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le h).trans_lt (pow_lt_pow_right₀ hy j.isLt)
  rw [eq_neg_of_add_eq_zero_right he,P.1.map_neg,map_pow] at ht
  exact lt_irrefl _ ht

variable [IsAlgClosed k] [submoduleInProof_4 k Ω]

theorem finiteRootEquation (P : valuationSubringInProof k Ω) (hx : P.1 x ≤ 1)
    (p : Fin n → Polynomial k)
    (he : y^n + ∑ j : Fin n, Polynomial.aeval x (p j) * y^j.val = 0) :
    P.1 y ≤ 1 ∧ (P.ev y)^n + ∑ j : Fin n, (p j).eval (P.ev x) * (P.ev y)^j.val = 0 := by
  have hy := finiteRootRegular P hx p he
  refine ⟨hy,?_⟩
  let f : MvPolynomial (Fin 2) k := X 1 ^ n + ∑ j : Fin n,
    (∑ i ∈ Finset.range ((p j).natDegree+1), C ((p j).coeff i) * X 0 ^ i) * X 1 ^ j.val
  have hr (i : Fin 2) : P.1 (![x,y] i) ≤ 1 := by
    fin_cases i
    · exact hx
    · exact hy
  have hf : aeval ![x,y] f = 0 := by
    simpa [f,Polynomial.aeval_eq_sum_range,Algebra.smul_def] using he
  have h := (P.mvPolynomialIdentity_35 ![x,y] hr f).2
  rw [hf,show P.ev 0 = 0 from P.optionEquivLeftEqAeval (by simp)] at h
  simpa [f,Polynomial.eval_eq_sum_range] using h.symm

theorem evAffine (P : valuationSubringInProof k Ω) (hy : P.1 y ≤ 1) (u b : k) :
    P.ev (algebraMap k Ω u * y + algebraMap k Ω b) = u * P.ev y + b := by
  let f : MvPolynomial Unit k := C u * X () + C b
  simpa [f] using (P.mvPolynomialIdentity_35 (fun _ : Unit => y) (fun _ => hy) f).2

#print axioms finiteRootEquation
end Buchi.S4
