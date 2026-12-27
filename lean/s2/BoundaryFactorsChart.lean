import BoundaryFactors

open MordellPlaneCurves.Arithmetic.PlaneModel Buchi.S3.Param MvPolynomial
namespace Buchi.S2.BoundaryFactors
noncomputable section
local notation "AA" => AlgebraicNumbers

/-- The affine chart on the line at infinity with first coordinate 1. -/
def chart (F : Binary) : Polynomial AA := aeval ![1,Polynomial.X] (top F)

private theorem chart_sum (F : Binary) :
    chart F = ∑ m ∈ (top F).support,
      Polynomial.C ((top F).coeff m : AA) * Polynomial.X ^ m 1 := by
  unfold chart
  conv_lhs => rw [(top F).as_sum, aeval_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]

private theorem exponents {F : Binary} {m : Fin 2 →₀ ℕ} (hm : m ∈ (top F).support) :
    F.totalDegree = m 0 + m 1 := by
  have h := (homogeneousComponent_isHomogeneous F.totalDegree F).degree_eq_sum_deg_support hm
  change F.totalDegree = m.sum (fun _ n => n) at h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem chart_degree (F : Binary) : (chart F).natDegree ≤ F.totalDegree := by
  rw [chart_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    ((Nat.le_add_left _ _).trans (exponents hm).symm.le)

theorem chart_axis (F : Binary) (s : AA) :
    aeval ![0,s] (top F) = (chart F).coeff F.totalDegree * s ^ F.totalDegree := by
  rw [chart_sum, Polynomial.finsetSum_coeff, Finset.sum_mul]
  conv_lhs => rw [(top F).as_sum, aeval_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
    Polynomial.coeff_C_mul_X_pow]
  have h := exponents hm
  by_cases h0 : m 0 = 0
  · simp [h,h0]
  · have hn : m 1 ≠ F.totalDegree := by omega
    simp [zero_pow h0, Ne.symm hn]

theorem chart_scale (F : Binary) {x : AA} (hx : x ≠ 0) (s : AA) :
    aeval ![x,s] (top F) = x ^ F.totalDegree * (chart F).eval (s / x) := by
  rw [chart_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  conv_lhs => rw [(top F).as_sum, aeval_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
    Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [exponents hm, pow_add, div_pow]
  field_simp

#print axioms chart_axis
#print axioms chart_scale
end
end Buchi.S2.BoundaryFactors
