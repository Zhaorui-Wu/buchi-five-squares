import Mathlib

namespace Buchi.S4

variable {k : Type} [Field k]

noncomputable def shear (c : k) : MvPolynomial (Fin 2) k →+* Polynomial (Polynomial k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X]

open Polynomial

private theorem size_pair (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ n => n) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

/-- The top homogeneous form at (1,X). -/
noncomputable def topSlope (p : MvPolynomial (Fin 2) k) : Polynomial k :=
  ∑ m ∈ p.support, if p.totalDegree = m 0 + m 1 then C (p.coeff m) * X ^ m 1 else 0

theorem topSlope_ne_zero (p : MvPolynomial (Fin 2) k) (hp : p ≠ 0) :
    topSlope p ≠ 0 := by
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (fun m => m.sum fun _ n => n)
  change p.totalDegree = _ at he
  rw [size_pair] at he
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, finsetSum_coeff, Finset.sum_eq_single_of_mem m hm]
    · simp [he]
    intro n _ hnm
    by_cases hn : p.totalDegree = n 0 + n 1
    · have hh : m 1 ≠ n 1 := by
        intro eq
        apply hnm
        ext i
        fin_cases i
        · change n 0 = m 0
          omega
        · exact eq.symm
      simp [hn, hh]
    · simp [hn]
  intro h
  rw [h, coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc.symm

private theorem shear_sum (p : MvPolynomial (Fin 2) k) (c : k) :
    shear c p = ∑ m ∈ p.support, C (C (p.coeff m)) *
      (X ^ m 0 * (C X + C (C c) * X) ^ m 1) := by
  simp only [shear, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    Fin.prod_univ_two, RingHom.comp_apply]
  rfl

private theorem line_degree (c : k) :
    (C X + C (C c) * X).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le (by simp)
  exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem shear_term_degree (a c : k) (i j : ℕ) :
    (C (C a) * (X ^ i * (C X + C (C c) * X) ^ j)).natDegree ≤ i + j := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (natDegree_X_pow_le _)
  simpa using natDegree_pow_le_of_le j (line_degree c)

theorem shear_degree (p : MvPolynomial (Fin 2) k) (c : k) :
    (shear c p).natDegree ≤ p.totalDegree := by
  rw [shear_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have h := MvPolynomial.le_totalDegree hm
  rw [size_pair] at h
  exact (shear_term_degree _ _ _ _).trans h

private theorem line_power (c : k) (j : ℕ) :
    ((C X + C (C c) * X) ^ j).coeff j = C c ^ j := by
  have h := coeff_pow_of_natDegree_le (m := j) (line_degree c)
  simpa [coeff_add, coeff_C_mul] using h

theorem shear_top (p : MvPolynomial (Fin 2) k) (c : k) :
    (shear c p).coeff p.totalDegree = C ((topSlope p).eval c) := by
  rw [shear_sum, finsetSum_coeff, topSlope, eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h := MvPolynomial.le_totalDegree hm
  rw [size_pair] at h
  by_cases he : p.totalDegree = m 0 + m 1
  · rw [ite_eq_left he, he, add_comm (m 0), coeff_C_mul, coeff_X_pow_mul, line_power]
    simp
  · rw [ite_eq_right he, eval_zero, map_zero (C : k →+* Polynomial k)]
    exact coeff_eq_zero_of_natDegree_lt ((shear_term_degree (p.coeff m) c (m 0) (m 1)).trans_lt
      (lt_of_le_of_ne h (Ne.symm he)))

/-- A linear projection with degree exactly the total degree of p.
The leading coefficient is a nonzero scalar even over the polynomial ring. -/
theorem fullShear [Infinite k] (p : MvPolynomial (Fin 2) k) (hp : p ≠ 0) :
    ∃ c : k, (shear c p).natDegree = p.totalDegree ∧ IsUnit (shear c p).leadingCoeff := by
  obtain ⟨c,hc⟩ : ∃ c, (topSlope p).eval c ≠ 0 := by
    by_contra! h
    exact topSlope_ne_zero p hp (Polynomial.funext fun c => by rw [h, eval_zero])
  have hu : IsUnit ((shear c p).coeff p.totalDegree) := by
    rw [shear_top, isUnit_C]
    exact isUnit_iff_ne_zero.mpr hc
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (shear_degree p c) hu.ne_zero
  exact ⟨c, hd, by rw [leadingCoeff, hd]; exact hu⟩

#print axioms fullShear
end Buchi.S4
