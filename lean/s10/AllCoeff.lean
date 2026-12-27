import JetTrunc

open MvPolynomial
namespace Buchi.S10

/-- A uniform weighted bound for every scalar specialization holds
coefficientwise, even when the parameter set is infinite. -/
theorem all_coeff {σ ι k : Type} [Field k] [Infinite k] (b : ι → ℕ) (d : ℕ)
    (F : MvPolynomial σ (MvPolynomial ι k))
    (h : ∀ v : σ → k, eval (fun i => C (v i)) F ∈ globalB k b d)
    (a : σ →₀ ℕ) : F.coeff a ∈ globalB k b d := by
  classical
  rw [global_mem_iff]
  intro j hj
  by_contra! hgt
  let P : MvPolynomial σ k := ∑ u ∈ F.support, monomial u ((F.coeff u).coeff j)
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro v
    have hz : (eval (fun i => C (v i)) F).coeff j = 0 :=
      notMem_support_iff.mp fun hmem => hgt.not_ge ((global_mem_iff _ _ _).mp (h v) j hmem)
    rw [map_zero, ← hz]
    unfold P
    conv_rhs => rw [F.as_sum]
    rw [map_sum, map_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod]
    rw [mul_comm (F.coeff u), coeff_C_mul, mul_comm]
  have ha : a ∈ F.support := mem_support_iff.mpr (by
    intro hz
    simp [hz] at hj)
  apply mem_support_iff.mp hj
  have he := congrArg (fun q : MvPolynomial σ k => q.coeff a) hp
  simpa [P, coeff_sum, ha] using he

#print axioms all_coeff
end Buchi.S10
