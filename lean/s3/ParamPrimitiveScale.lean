import Mathlib

open MvPolynomial
noncomputable section
namespace Buchi.S3.Param

variable {P : MvPolynomial (Fin 2) ℤ} {a : ℕ} {K : Type*} [CommRing K]

theorem integralDirection (hp : P.IsHomogeneous a) (x y : ℤ) (z : K) :
    aeval ![(x:K)*z,(y:K)*z] P = (eval ![x,y] P : K) * z^a := by
  rw [P.as_sum, aeval_sum, eval_sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := hp.degree_eq_sum_deg_support hm
  change a = m.sum (fun _ n => n) at h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  simp only [aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
    Int.cast_mul, Int.cast_pow, mul_pow]
  rw [h, pow_add]
  ring

end Buchi.S3.Param
