import ParamPrimitiveLow

/-! Recovering an integral coordinate from a bounded nonzero kernel vector. -/
namespace Buchi.S3.Param
noncomputable section
open Polynomial Buchi.S4.Window MordellPlaneCurves.Arithmetic.PlaneModel
local notation "AA" => AlgebraicNumbers

private def recoverPoly {N : ℕ} (v : Fin (N+1) → ℤ) : ℤ[X] :=
  ∑ i, Polynomial.C (v i) * X^i.val

private theorem recoverPoly_coeff {N : ℕ} (v : Fin (N+1) → ℤ) (i : Fin (N+1)) :
    (recoverPoly v).coeff i.val = v i := by
  rw [recoverPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hji (Fin.ext h.symm))]
  · simp

private theorem recoverPoly_degree {N : ℕ} (v : Fin (N+1) → ℤ) :
    (recoverPoly v).natDegree ≤ N := by
  unfold recoverPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow _).le.trans (Nat.le_of_lt_succ i.isLt))

private theorem recoverPoly_bound {N : ℕ} (v : Fin (N+1) → ℤ) {H : ℝ}
    (hv : ∀ i, |(v i:ℝ)| ≤ Real.exp H) (j : ℕ) :
    |((recoverPoly v).coeff j:ℝ)| ≤ Real.exp H := by
  by_cases h : j < N+1
  · rw [recoverPoly_coeff v ⟨j,h⟩]
    exact hv _
  · rw [coeff_eq_zero_of_natDegree_lt
      ((recoverPoly_degree v).trans_lt (Nat.lt_of_succ_le (le_of_not_gt h)))]
    simpa using (Real.exp_pos H).le

variable {E : Type} [Field E] [Algebra AA E] [Algebra ℚ E]
    {t b : E} {l : ℝ}

/-- The true block is the denominator. If it vanished, transcendence would
also kill the polynomial from the false block, contradicting nontriviality. -/
theorem recoverCoordinateBound {N : ℕ} {H : ℝ} (ht : Transcendental AA t)
    (c : Bool × Fin (N+1) → ℤ) (hc : c ≠ 0)
    (hc' : ∀ i, |(c i:ℝ)| ≤ Real.exp H)
    (hz : ∑ i : Bool × Fin (N+1), (c i:ℚ) • ((if i.1 then b else 1) * t^i.2.val) = 0) :
    ∃ p q : ℤ[X], q ≠ 0 ∧ b * aeval t q = aeval t p ∧
      p.natDegree ≤ N ∧ q.natDegree ≤ N ∧
      (∀ i, |(p.coeff i:ℝ)| ≤ Real.exp H) ∧ ∀ i, |(q.coeff i:ℝ)| ≤ Real.exp H := by
  let P := fun u : Bool => recoverPoly (fun i => c (u,i))
  have hv (u : Bool) : aeval t (P u) =
      ∑ i : Fin (N+1), (c (u,i):ℚ) • t^i.val := by
    simp [P, recoverPoly, Algebra.smul_def, eq_intCast]
  have he : b * aeval t (P true) + aeval t (P false) = 0 := by
    rw [hv, hv, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at hz
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_smul_comm] using hz
  have hn : P true ≠ 0 := by
    intro hq
    rw [hq, map_zero, mul_zero, zero_add] at he
    have hp : P false = 0 := by
      rw [← aeval_map_algebraMap AA] at he
      exact (Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective ℤ AA)).mp
        ((map_eq_zero_iff _ (transcendental_iff_injective.mp ht)).mp he)
    apply hc
    funext i
    have h : P i.1 = 0 := by cases i.1 <;> assumption
    have hi : (P i.1).coeff i.2.val = c i := recoverPoly_coeff (fun j => c (i.1,j)) i.2
    rw [h, coeff_zero] at hi
    exact hi.symm
  refine ⟨-P false, P true, hn, ?_, ?_, recoverPoly_degree _, ?_, ?_⟩
  · rw [map_neg]
    exact eq_neg_of_add_eq_zero_left he
  · rw [natDegree_neg]
    exact recoverPoly_degree _
  · intro i
    rw [coeff_neg, Int.cast_neg, abs_neg]
    exact recoverPoly_bound (fun j => c (false,j)) (fun j => hc' (false,j)) i
  · exact recoverPoly_bound (fun j => c (true,j)) (fun j => hc' (true,j))

theorem recoverCoordinate (ht : Transcendental AA t)
    (c : Bool × Fin (B+1) → ℤ) (hc : c ≠ 0)
    (hc' : ∀ i, |(c i:ℝ)| ≤ Real.exp ((B:ℝ)^35*l))
    (hz : ∑ i : Bool × Fin (B+1), (c i:ℚ) • ((if i.1 then b else 1) * t^i.2.val) = 0) :
    IntegralCoordinate l t b :=
  recoverCoordinateBound (N := B) (H := (B:ℝ)^35*l) ht c hc hc' hz

#print axioms recoverCoordinate
end
end Buchi.S3.Param
