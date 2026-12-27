import ParamRelationPower
import ParamRelationBudget

/-! Converting an integral plane polynomial into the scaled power-basis
matrix costs only one additional power of the degree bound. -/

open MvPolynomial Buchi.S2
namespace Buchi.S3.Param
variable {n : ℕ}

theorem relationMatrix_mass (A : ℤ) (q : Fin n → Polynomial ℤ) (R : MvPolynomial (Fin 2) ℤ)
    {B d e : ℕ} {l : ℝ} (hB : 8 ≤ B) (_hn : 0 < n) (hn' : n ≤ B)
    (hl : 1 ≤ l) (hA : |(A:ℝ)| ≤ Real.exp l)
    (hq : ∀ i, (q i).natDegree ≤ B) (hc : ∀ i j, |((q i).coeff j:ℝ)| ≤ Real.exp l)
    (hr : R.totalDegree ≤ d) (hd : d ≤ B^5) (he : 19 ≤ e)
    (hm : coeffMass R ≤ Real.exp (2*(B:ℝ)^e*l)) (i j : Fin n) (t : ℕ) :
    |((relationMatrix A q d R i j).coeff t:ℝ)| ≤ Real.exp ((B:ℝ)^(e+1)*l) := by
  apply le_trans _ (relationBudget hB hd he hl)
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [relationMatrix,Matrix.sum_apply,Polynomial.finsetSum_coeff,Int.cast_sum,
    coeffMass,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [Matrix.smul_apply,smul_eq_mul]
  have hk := (le_degreeOf_of_mem_support 0 hv).trans ((degreeOf_le_totalDegree R 0).trans hr)
  exact relation_term A q hn' (Real.one_le_exp (zero_le_one.trans hl)) hA hq hc
    (R.coeff v) (v 1) hk i j t

#print axioms relationMatrix_mass
end Buchi.S3.Param
