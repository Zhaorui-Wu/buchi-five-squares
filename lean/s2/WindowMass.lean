import WindowMassBasic
import WindowSubst

open MvPolynomial
namespace Buchi.S2
noncomputable section
local notation "Poly" => MvPolynomial (Fin 2) ℤ

theorem window_card (P : Poly) (r : ℕ) (hP : P.totalDegree ≤ r) :
    P.support.card ≤ (r+1)^2 := by
  let s := Finset.range (r+1)
  have he (e : Fin 2 →₀ ℕ) (h : e ∈ P.support) (i : Fin 2) : e i ∈ s :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (degreeOf_le_iff.mp ((degreeOf_le_totalDegree P i).trans hP) e h))
  rw [sq, ← Finset.card_range (r+1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e => (e 0, e 1)) ?_ ?_
  · intro e h
    exact Finset.mem_product.mpr ⟨he e h 0,he e h 1⟩
  · intro e _ d _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

private theorem square_mass (i : Fin 2) : coeffMass (X i ^ 2) = 1 := by
  rw [X_pow_eq_monomial, coeffMass_monomial, Int.cast_one, abs_one]

theorem window_monomial (e : Fin 2 →₀ ℕ) (a : ℤ) :
    coeffMass (windowSubst (monomial e a)) ≤ |(a : ℝ)| * 3 ^ e 1 := by
  let Q : Poly := X 1 ^ 2 - X 0 ^ 2 - 1
  have hq : coeffMass Q ≤ 3 := by
    unfold Q
    refine (coeffMass_sub ..).trans ((add_le_add_left (coeffMass_sub ..) _).trans ?_)
    rw [coeffMass_one, square_mass, square_mass]
    norm_num
  let f : Fin 2 → Poly := ![X 0 ^ 2, Q]
  have hprod : ∏ i ∈ e.support, f i ^ e i = (X 0 ^ 2) ^ e 0 * Q ^ e 1 := by
    change e.prod (fun i n => f i ^ n) = _
    rw [Finsupp.prod_pow, Fin.prod_univ_two]
    rfl
  rw [windowSubst, bind₁_monomial]
  change coeffMass (C a * ∏ i ∈ e.support, f i ^ e i) ≤ _
  rw [hprod]
  refine (coeffMass_mul ..).trans ?_
  rw [C_apply, coeffMass_monomial]
  refine mul_le_mul_of_nonneg_left ((coeffMass_mul ..).trans ?_) (abs_nonneg _)
  have hx : coeffMass ((X (0 : Fin 2) ^ 2) ^ e 0) ≤ 1 := by
    refine (coeffMass_pow ..).trans ?_
    rw [square_mass, one_pow]
  have hy : coeffMass (Q ^ e 1) ≤ 3 ^ e 1 :=
    (coeffMass_pow ..).trans (pow_le_pow_left₀ (coeffMass_nonneg _) hq _)
  exact (mul_le_mul hx hy (coeffMass_nonneg _) zero_le_one).trans (one_mul _).le

theorem window_bound (P : Poly) (r : ℕ) (l : ℝ)
    (hP : P.totalDegree ≤ r) (hc : ∀ e, |(P.coeff e : ℝ)| ≤ Real.exp l) :
    coeffMass (windowSubst P) ≤ ((r:ℝ)+1)^2 * (Real.exp l * 3^r) := by
  have he : windowSubst P = ∑ e ∈ P.support, windowSubst (monomial e (P.coeff e)) := by
    unfold windowSubst
    conv_lhs => rw [P.as_sum, map_sum]
  rw [he]
  refine (coeffMass_sum ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ P.support, Real.exp l * 3^r := by
      apply Finset.sum_le_sum
      intro e h
      have h1 := degreeOf_le_iff.mp ((degreeOf_le_totalDegree P 1).trans hP) e h
      exact (window_monomial e _).trans (mul_le_mul (hc e)
        (pow_le_pow_right₀ (by norm_num) h1) (by positivity) (Real.exp_pos l).le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card P r hP) (by positivity)

theorem windowMass (P : Poly) (r : ℕ) (l : ℝ) (hr : 0 < r)
    (hP : P.totalDegree ≤ r) (hc : ∀ e, |(P.coeff e : ℝ)| ≤ Real.exp l) :
    ∑ e ∈ (windowSubst P).support, |((windowSubst P).coeff e : ℝ)| ≤
      Real.exp (l + 3 * (2 * (r:ℝ))) := by
  have h3 : (3:ℝ) ≤ Real.exp 2 :=
    (show (3:ℝ) ≤ 2 + 1 by norm_num).trans (Real.add_one_le_exp 2)
  refine (window_bound P r l hP hc).trans ?_
  calc
    _ ≤ Real.exp r ^ 2 * (Real.exp l * Real.exp 2 ^ r) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h3 _) (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ = Real.exp (l + 4 * (r:ℝ)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith [(show (0:ℝ) < r by exact_mod_cast hr)]

#print axioms windowMass
end
end Buchi.S2
