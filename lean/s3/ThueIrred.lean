import Mathlib

/-! Irreducibility of the affine Thue equation from its Kummer model.
Restrict a factor to (tY,Y). Its constant term is nonzero, so it cannot
disappear upon restriction. If it vanishes at Y = 1/u, its reverse
must be a multiple of the minimal polynomial of u. -/

namespace Buchi.S3.Thue
noncomputable section
open Polynomial

variable {k F E : Type} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {j : ℕ} {t f : F} {u : E} {μ : k} {J : MvPolynomial (Fin 2) k}

private def line (t : F) : MvPolynomial (Fin 2) k →+* F[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap k F)) ![C t * X, X]

private lemma line_degree (t : F) (p : MvPolynomial (Fin 2) k) :
    (line t p).natDegree ≤ p.totalDegree := by
  have h : line t p = ∑ d ∈ p.support,
      C (algebraMap k F (p.coeff d)) * ((C t * X)^d 0 * X^d 1) := by
    simp only [line, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
      Fin.prod_univ_two, RingHom.comp_apply]
    rfl
  rw [h]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  have hdeg := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    ((Nat.add_le_add ?_ (natDegree_X_pow_le _)).trans hdeg))
  have h1 : (C t * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le (d 0) h1

private lemma line_eval (t : F) (x : E) (p : MvPolynomial (Fin 2) k) :
    aeval x (line t p) = MvPolynomial.aeval ![algebraMap F E t * x, x] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [line, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    fin_cases i <;> simp [line]

private lemma root_degree (hu : u ≠ 0) (hm : X^j - C f = minpoly F u)
    (p : MvPolynomial (Fin 2) k) (hc : MvPolynomial.constantCoeff p ≠ 0)
    (he : MvPolynomial.aeval ![algebraMap F E t / u, 1 / u] p = 0) :
    j ≤ p.totalDegree := by
  have hn : line t p ≠ 0 := by
    intro h
    have h0 := line_eval t (0 : E) p
    rw [h, map_zero, mul_zero, show (![0,0] : Fin 2 → E) = 0 by
      funext i; fin_cases i <;> rfl, MvPolynomial.aeval_zero] at h0
    exact hc ((map_eq_zero _).mp h0.symm)
  have h1 : aeval u⁻¹ (line t p) = 0 := by
    rw [line_eval]
    simpa only [div_eq_mul_inv, one_mul] using he
  let _ : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu)
  have h2 := (eval₂_reverse_eq_zero_iff (algebraMap F E) u⁻¹ (line t p)).mpr h1
  rw [invOf_eq_inv, inv_inv, ← aeval_def] at h2
  have h3 := natDegree_le_of_dvd (minpoly.dvd F u h2) (mt reverse_eq_zero.mp hn)
  rw [← hm, natDegree_X_pow_sub_C] at h3
  exact h3.trans ((reverse_natDegree_le _).trans (line_degree t p))

/-- No algebraic closure or characteristic assumptions on the constant
field are needed once the degree of the Kummer extension is known. -/
theorem thueIrred (hj : 4 ≤ j) (hJ : J.IsHomogeneous j) (hμ : μ ≠ 0)
    (hu : u ≠ 0) (hm : X^j - C f = minpoly F u)
    (he : MvPolynomial.aeval ![algebraMap F E t / u, 1 / u]
      (J - MvPolynomial.C μ) = 0) :
    Irreducible (J - MvPolynomial.C μ) := by
  have hc : MvPolynomial.constantCoeff (J - MvPolynomial.C μ) ≠ 0 := by
    have h0 : J.constantCoeff = 0 := hJ.coeff_eq_zero (by simp; omega)
    simpa [h0] using hμ
  have hd := (MvPolynomial.totalDegree_sub_C_le J μ).trans hJ.totalDegree_le
  refine ⟨fun h => (h.map (MvPolynomial.aeval ![algebraMap F E t / u, 1 / u])).ne_zero he, ?_⟩
  intro p q hpq
  rw [hpq, map_mul] at hc he
  have hp := left_ne_zero_of_mul hc
  have hq := right_ne_zero_of_mul hc
  rw [hpq, MvPolynomial.totalDegree_mul_of_isDomain
    (fun e => hp (by rw [e, map_zero])) (fun e => hq (by rw [e, map_zero]))] at hd
  rcases mul_eq_zero.mp he with h | h
  · have := root_degree hu hm p hp h
    exact Or.inr (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hq, by omega⟩)
  · have := root_degree hu hm q hq h
    exact Or.inl (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hp, by omega⟩)

#print axioms thueIrred

end
end Buchi.S3.Thue
