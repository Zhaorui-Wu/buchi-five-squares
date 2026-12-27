import Mathlib

/-! Homogeneous Sylvester divisibility, including the chart at infinity.
The adjugate is applied to both extreme monomials. -/

open Polynomial
noncomputable section
namespace Buchi.S3.Param

def point (n : ℕ) (r s : ℤ) (P : ℤ[X]) :=
  MvPolynomial.eval ![r,s] (P.homogenize n)

theorem point_sum (n : ℕ) (r s : ℤ) (P : ℤ[X]) :
    point n r s P = ∑ i ∈ Finset.range (n+1), P.coeff i * r^i * s^(n-i) := by
  simp only [point, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.update_eq_add_single, Finsupp.prod_add_index',
    Finsupp.prod_single_index, Finsupp.prod_single_index]
  all_goals simp [mul_assoc, mul_comm, mul_left_comm, pow_add]

variable {a : ℕ} {r s c : ℤ} {W U P : ℤ[X]}

theorem point_dvd (hw : W ≠ 0) (hd : W.natDegree ≤ a) (hp : P ∣ W) :
    point P.natDegree r s P ∣ point a r s W := by
  obtain ⟨Q,rfl⟩ := hp
  rw [natDegree_mul (left_ne_zero_of_mul hw) (right_ne_zero_of_mul hw)] at hd
  have he : (P*Q).homogenize a =
      P.homogenize P.natDegree * Q.homogenize (a - P.natDegree) := by
    rw [← homogenize_mul _ _ le_rfl (by omega : Q.natDegree ≤ a - P.natDegree),
      Nat.add_sub_of_le (by omega)]
  unfold point
  rw [he, map_mul]
  exact dvd_mul_right _ _

private theorem adjForm (ha : 0 < a) (hw : W.natDegree ≤ a) (hu : U.natDegree ≤ a)
    {i : ℕ} (hi : i < a + a) :
    ∃ p q : ℤ[X], p.natDegree ≤ a-1 ∧ q.natDegree ≤ a-1 ∧
      W*p + U*q = C (W.resultant U a a) * X^i := by
  let z : degreeLT ℤ (a+a) := ⟨X^i, by rw [mem_degreeLT, degree_X_pow]; exact_mod_cast hi⟩
  let v := adjSylvester W U z (m := a) (n := a)
  have he : (sylvesterMap W U hw hu v).1 = _ :=
    congr(($(sylvesterMap_comp_adjSylvester W U hw hu) z).1)
  have hdeg (p : degreeLT ℤ a) : p.val.natDegree ≤ a-1 := by
    by_cases h : p.val = 0
    · simp [h]
    have := (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.2)
    omega
  exact ⟨v.2, v.1, hdeg _, hdeg _, by simpa [Algebra.smul_def, z] using he⟩

theorem resultant_dvd_of_point (ha : 0 < a) (hw : W.natDegree ≤ a)
    (hu : U.natDegree ≤ a) (hrs : IsCoprime r s)
    (h₁ : c ∣ point a r s W) (h₂ : c ∣ point a r s U) :
    c ∣ W.resultant U a a := by
  let n := a + (a-1)
  have h (i : ℕ) (hi : i ≤ n) :
      c ∣ W.resultant U a a * (r^i * s^(n-i)) := by
    obtain ⟨p,q,hp,hq,he⟩ := adjForm ha hw hu (show i < a+a by unfold n at hi; omega)
    have e := congrArg (fun P : ℤ[X] => MvPolynomial.eval ![r,s] (P.homogenize n)) he
    rw [homogenize_add, homogenize_mul _ _ hw hp, homogenize_mul _ _ hu hq,
      homogenize_C_mul, homogenize_X_pow hi, map_add, map_mul, map_mul, map_mul,
      MvPolynomial.eval_C, map_mul, map_pow, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_X] at e
    rw [← show _ = W.resultant U a a * (r^i * s^(n-i)) from e]
    exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  have hr : c ∣ W.resultant U a a * r^n := by simpa using h n le_rfl
  have hs : c ∣ W.resultant U a a * s^n := by simpa using h 0 (Nat.zero_le _)
  have hcop : IsCoprime (r^n) (s^n) := hrs.pow_left.pow_right
  obtain ⟨x,y,hxy⟩ := hcop
  convert dvd_add (dvd_mul_of_dvd_right hr x) (dvd_mul_of_dvd_right hs y) using 1
  linear_combination -W.resultant U a a * hxy

#print axioms resultant_dvd_of_point
end Buchi.S3.Param
