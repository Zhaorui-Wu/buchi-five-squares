import Mathlib

/-! Pull back the projective closure of a plane curve along binary forms.
The two formulas use no division, including at the poles. -/

open MvPolynomial
noncomputable section
namespace Buchi.S3.Param

local notation "Form" => MvPolynomial (Fin 2) ℤ
variable {F W U V : Form} {a : ℕ} {K : Type*} [CommRing K]

def planeLift (F W U V : Form) : Form :=
  ∑ m ∈ F.support, C (F.coeff m) *
    ((U^(m 0) * V^(m 1)) * W^(F.totalDegree - m.degree))

theorem planeLift_homogeneous (F : Form)
    (hW : W.IsHomogeneous a) (hU : U.IsHomogeneous a) (hV : V.IsHomogeneous a) :
    (planeLift F W U V).IsHomogeneous (a*F.totalDegree) := by
  apply IsHomogeneous.sum
  intro m hm
  have hd : m.degree ≤ F.totalDegree := le_totalDegree hm
  have e : a*(m 0) + a*(m 1) + a*(F.totalDegree - m.degree) = a*F.totalDegree := by
    rw [← mul_add, ← mul_add, ← Fin.sum_univ_two m, ← Finsupp.degree_eq_sum, Nat.add_sub_of_le hd]
  rw [← e]
  exact (((hU.pow _).mul (hV.pow _)).mul (hW.pow _)).C_mul _

theorem planeLift_eval (F W U V : Form) (z v : Fin 2 → K)
    (hu : v 0 * aeval z W = aeval z U) (hv : v 1 * aeval z W = aeval z V) :
    aeval z (planeLift F W U V) = aeval v F * (aeval z W)^F.totalDegree := by
  unfold planeLift
  rw [aeval_sum]
  conv_rhs => lhs; rw [F.as_sum]
  rw [aeval_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree ≤ F.totalDegree := le_totalDegree hm
  simp only [map_mul, map_pow, aeval_C, ← hu, ← hv, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_pow]
  have h : aeval z W ^ (m 0) * aeval z W ^ (m 1) *
      aeval z W ^ (F.totalDegree - m.degree) = aeval z W ^ F.totalDegree := by
    rw [← pow_add, ← pow_add, ← Fin.sum_univ_two m, ← Finsupp.degree_eq_sum, Nat.add_sub_of_le hd]
  rw [← h]
  ring

theorem planeLift_pole (F W U V : Form) (z : Fin 2 → K) (hw : aeval z W = 0) :
    aeval z (planeLift F W U V) =
      aeval ![aeval z U,aeval z V] (homogeneousComponent F.totalDegree F) := by
  rw [planeLift, aeval_sum, homogeneousComponent_apply, aeval_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree ≤ F.totalDegree := le_totalDegree hm
  simp only [map_mul, map_pow, aeval_C, hw, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split
  · rename_i he; rw [he, Nat.sub_self, pow_zero, mul_one]
  · rename_i he; rw [zero_pow (by omega : F.totalDegree - m.degree ≠ 0), mul_zero, mul_zero]

end Buchi.S3.Param
