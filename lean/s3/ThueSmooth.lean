import Mathlib

/-! §3. The projective Thue model J(R,S) = μ T^j.  We work over the
geometric coefficient field; the two binary charts include both axes. -/

open MvPolynomial
namespace Buchi.S3.Thue

variable {k : Type*} [Field k] {j : ℕ} {J : MvPolynomial (Fin 2) k}

theorem eval_scale (hJ : J.IsHomogeneous j) (u : k) (x : Fin 2 → k) :
    eval (fun i => u * x i) J = u^j * eval x J := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, eval₂, eval₂,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finsupp.mem_support_iff] at hd
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    ← hJ hd, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  ring

private theorem chart_derivative (v : Fin 2 → Polynomial k) (i : Fin 2)
    (hv : ∀ a, Polynomial.derivative (v a) = if a = i then 1 else 0)
    (F : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (eval₂Hom Polynomial.C v F) =
      eval₂Hom Polynomial.C v (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, eval₂Hom_X',
      hv, pderiv_X, Pi.single_apply, apply_ite, map_zero, map_one]
    split <;> simp_all

theorem chart_eval (v : Fin 2 → Polynomial k) (x : k) (F : MvPolynomial (Fin 2) k) :
    Polynomial.aeval x (eval₂Hom Polynomial.C v F) =
      eval (fun i => Polynomial.aeval x (v i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp => simp only [map_mul, eval₂Hom_X', eval_X, hp]

private theorem chart_regular (hJ : J.IsHomogeneous j)
    (v : Fin 2 → Polynomial k) (i : Fin 2)
    (hv : ∀ a, Polynomial.derivative (v a) = if a = i then 1 else 0)
    (hs : (eval₂Hom Polynomial.C v J).Separable)
    (u x : k) (z : Fin 2 → k)
    (hx : (fun a => Polynomial.aeval x (v a)) = (fun a => u * z a))
    (h0 : eval z J = 0) (h1 : eval z (pderiv i J) = 0) : False := by
  have he : Polynomial.aeval x (eval₂Hom Polynomial.C v J) = 0 := by
    rw [chart_eval, hx, eval_scale hJ, h0, mul_zero]
  apply hs.aeval_derivative_ne_zero he
  rw [chart_derivative v i hv, chart_eval, hx, eval_scale hJ.pderiv, h1, mul_zero]

/-- Squarefreeness on both binary charts rules out singularities on T = 0. -/
theorem boundary_regular (hJ : J.IsHomogeneous j)
    (hR : (eval₂Hom Polynomial.C ![Polynomial.X,1] J).Separable)
    (hS : (eval₂Hom Polynomial.C ![1,Polynomial.X] J).Separable)
    {r s : k} (hrs : r ≠ 0 ∨ s ≠ 0) (h0 : eval ![r,s] J = 0)
    (h1 : eval ![r,s] (pderiv 0 J) = 0) (h2 : eval ![r,s] (pderiv 1 J) = 0) : False := by
  rcases hrs with hr | hs
  · refine chart_regular hJ _ 1 ?_ hS r⁻¹ (r⁻¹*s) ![r,s] ?_ h0 h2
    · intro a
      fin_cases a <;> simp
    · funext a
      fin_cases a <;> simp [hr]
  · refine chart_regular hJ _ 0 ?_ hR s⁻¹ (s⁻¹*r) ![r,s] ?_ h0 h1
    · intro a
      fin_cases a <;> simp
    · funext a
      fin_cases a <;> simp [hs]

/-- No nonzero projective triple simultaneously kills the equation
and its three partial derivatives. In fact j ≥ 1 suffices. -/
theorem projective_regular [CharZero k] (hj : 0 < j) (hJ : J.IsHomogeneous j)
    (hR : (eval₂Hom Polynomial.C ![Polynomial.X,1] J).Separable)
    (hS : (eval₂Hom Polynomial.C ![1,Polynomial.X] J).Separable)
    {μ r s t : k} (hμ : μ ≠ 0) (hrs : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0)
    (h0 : eval ![r,s] J - μ*t^j = 0)
    (h1 : eval ![r,s] (pderiv 0 J) = 0) (h2 : eval ![r,s] (pderiv 1 J) = 0)
    (h3 : -μ * (j:k) * t^(j-1) = 0) : False := by
  have ht : t = 0 := by
    by_contra ht
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hμ)
      (Nat.cast_ne_zero.mpr hj.ne')) (pow_ne_zero _ ht)) h3
  subst t
  simp only [zero_pow hj.ne', mul_zero, sub_zero] at h0
  exact boundary_regular hJ hR hS (by simpa using hrs) h0 h1 h2

variable {K : Type*} [Field K]

theorem chart_base_change (f : k →+* K) (v : Fin 2 → Polynomial k)
    (F : MvPolynomial (Fin 2) k) :
    (eval₂Hom Polynomial.C v F).map f =
      eval₂Hom Polynomial.C (fun i => (v i).map f) (map f F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p a hp => simp only [map_mul, Polynomial.map_mul, eval₂Hom_X', map_X, hp]

/-- It suffices to check squarefreeness in the two charts over the
original field, before passing to an algebraic closure. -/
theorem projective_regular_map [CharZero k] [CharZero K] (f : k →+* K)
    (hj : 0 < j) (hJ : J.IsHomogeneous j)
    (hR : Squarefree (eval₂Hom Polynomial.C ![Polynomial.X,1] J))
    (hS : Squarefree (eval₂Hom Polynomial.C ![1,Polynomial.X] J))
    {μ : k} {r s t : K} (hμ : μ ≠ 0) (hrs : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0)
    (h0 : eval ![r,s] (map f J) - f μ*t^j = 0)
    (h1 : eval ![r,s] (pderiv 0 (map f J)) = 0)
    (h2 : eval ![r,s] (pderiv 1 (map f J)) = 0)
    (h3 : -(f μ) * (j:K) * t^(j-1) = 0) : False := by
  refine projective_regular hj (hJ.map f) ?_ ?_ ((map_ne_zero f).mpr hμ) hrs h0 h1 h2 h3
  · have h := (PerfectField.separable_iff_squarefree.mpr hR).map (f := f)
    rw [chart_base_change, show (fun i => (![Polynomial.X,1] i).map f) =
        ![Polynomial.X,1] by funext i; fin_cases i <;> simp] at h
    exact h
  · have h := (PerfectField.separable_iff_squarefree.mpr hS).map (f := f)
    rw [chart_base_change, show (fun i => (![1,Polynomial.X] i).map f) =
        ![1,Polynomial.X] by funext i; fin_cases i <;> simp] at h
    exact h

#print axioms projective_regular_map
end Buchi.S3.Thue
