import PrimitivePoles

open AlgebraicFunctionFields.V
open scoped WithZero

namespace Buchi.S4

variable {k F : Type} [Field k] [Field F] [Algebra k F] {x y : F} {n : ℕ}

theorem polynomialValuationBound (P : valuationSubringInProof k F)
    (x : F) (p : Polynomial k) {d : ℕ} (hp : p.natDegree ≤ d) :
    P.1 (Polynomial.aeval x p) ≤ max (P.1 x) 1 ^ d := by
  rw [Polynomial.aeval_eq_sum_range]
  apply P.1.map_sum_le
  intro j hj
  rw [Algebra.smul_def, map_mul, map_pow]
  have h := (P.vAddIffValuation _).mp (P.algebraMapEqZero (p.coeff j)).ge
  apply (mul_le_of_le_one_left zero_le h).trans
  apply (pow_le_pow_left₀ zero_le (le_max_left _ (1 : ℤᵐ⁰)) j).trans
  exact pow_le_pow_right₀ (le_max_right _ _) ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hp)

/-- If y had a greater pole than x, every lower term would have
strictly smaller absolute value than the monic leading term. -/
theorem monicPoles [IsAlgClosed k] [submoduleInProof_4 k F]
    (p : Fin n → Polynomial k) (hp : ∀ i, (p i).natDegree ≤ n - i.val)
    (he : y ^ n + ∑ i : Fin n, Polynomial.aeval x (p i) * y ^ i.val = 0) :
    y ∈ pImpl (natDegreeBound k x)⁻ := by
  apply poleOrderIff.mpr
  intro P
  by_contra! h
  have h1 : 1 < P.1 y := lt_of_not_ge fun h' =>
    h.not_ge ((min_le_right _ _).trans ((P.vAddIffValuation _).mpr h'))
  have hy : 0 < P.1 y := zero_lt_one.trans h1
  have hy' : y ≠ 0 := fun e => hy.ne' (by rw [e, map_zero])
  have hx : P.1 x < P.1 y := by
    by_cases e : x = 0
    · rwa [e,map_zero]
    rw [P.subtypeIdentity e, P.subtypeIdentity hy', WithZero.exp_lt_exp, neg_lt_neg_iff]
    exact h.trans_le (min_le_left _ _)
  have ht : P.1 (∑ i : Fin n, Polynomial.aeval x (p i) * y ^ i.val) < P.1 y ^ n := by
    apply P.1.map_sum_lt' (pow_pos hy n)
    intro i _
    rw [map_mul, map_pow]
    have hlt := (polynomialValuationBound P x (p i) (hp i)).trans_lt
      (pow_lt_pow_left₀ (max_lt hx h1) zero_le (Nat.sub_pos_of_lt i.isLt).ne')
    have hmul := mul_lt_mul_of_pos_right hlt (pow_pos hy i.val)
    rwa [← pow_add, Nat.sub_add_cancel i.isLt.le] at hmul
  rw [eq_neg_of_add_eq_zero_right he, P.1.map_neg, map_pow] at ht
  exact lt_irrefl _ ht

#print axioms monicPoles
end Buchi.S4
