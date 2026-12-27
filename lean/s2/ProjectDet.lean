import WindowMassBasic

/-! Columnwise degree and coefficient bounds for the elimination in §2. -/
open MvPolynomial
open scoped Polynomial
namespace Buchi.S2
noncomputable section

variable {σ ι : Type} [DecidableEq σ]

private theorem mass_prod (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffMass_mul ..).trans (mul_le_mul_of_nonneg_left ih (coeffMass_nonneg _))

omit [DecidableEq σ] in
private theorem mass_sign (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    coeffMass (u • P) = coeffMass P := by
  rcases Int.units_eq_one_or u with h|h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul]
    simp [coeffMass]

theorem project_det_cols [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (d : ι → ℕ) (b : ι → ℝ)
    (h : ∀ i j, (M i j).totalDegree ≤ d j ∧ coeffMass (M i j) ≤ b j) :
    M.det.totalDegree ≤ ∑ j, d j ∧
    coeffMass M.det ≤ ((Fintype.card ι).factorial : ℝ) * ∏ j, b j := by
  rw [Matrix.det_apply]
  constructor
  · apply totalDegree_finsetSum_le
    intro g _
    refine (totalDegree_smul_le (Equiv.Perm.sign g : ℤ) _).trans ?_
    exact (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => (h (g i) i).1)
  · have hg (g : Equiv.Perm ι) :
        coeffMass (Equiv.Perm.sign g • ∏ i, M (g i) i) ≤ ∏ j, b j := by
      rw [mass_sign]
      exact (mass_prod ..).trans (Finset.prod_le_prod₀ (fun _ _ => coeffMass_nonneg _)
        (fun i _ => (h (g i) i).2))
    refine (coeffMass_sum ..).trans ((Finset.sum_le_sum (fun g _ => hg g)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

local notation "R" => MvPolynomial (Fin 2) ℤ

/-- In a Sylvester determinant the first a columns come from V and
the last n come from A, regardless of the chosen degree caps. -/
theorem project_det_raw (A V : R[X]) (a m n : ℕ) (A₀ V₀ : ℝ)
    (ha : 0 ≤ A₀) (hv : 0 ≤ V₀)
    (da : ∀ i, (A.coeff i).totalDegree ≤ m) (dv : ∀ i, (V.coeff i).totalDegree ≤ n)
    (ca : ∀ i, coeffMass (A.coeff i) ≤ A₀) (cv : ∀ i, coeffMass (V.coeff i) ≤ V₀) :
    (A.resultant V a n).totalDegree ≤ a*n+n*m ∧
      coeffMass (A.resultant V a n) ≤ ((a+n).factorial : ℝ)*A₀^n*V₀^a := by
  let d : Fin (a+n) → ℕ := Fin.addCases (fun _ => n) (fun _ => m)
  let b : Fin (a+n) → ℝ := Fin.addCases (fun _ => V₀) (fun _ => A₀)
  let M := Polynomial.sylvester A V a n
  have h (i j) : (M i j).totalDegree ≤ d j ∧ coeffMass (M i j) ≤ b j := by
    unfold M Polynomial.sylvester d b
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · rw [Matrix.of_apply, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      split
      · exact ⟨dv _,cv _⟩
      · simp [coeffMass,hv]
    · rw [Matrix.of_apply, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      split
      · exact ⟨da _,ca _⟩
      · simp [coeffMass,ha]
  obtain ⟨hd,hb⟩ := project_det_cols M d b h
  rw [Fin.sum_univ_add] at hd
  rw [Fin.prod_univ_add, Fintype.card_fin] at hb
  simp [d] at hd
  simp [b] at hb
  rw [mul_assoc, mul_comm (A₀^n)]
  exact ⟨hd,hb⟩

theorem project_det (A V : R[X]) (m n : ℕ) (A₀ V₀ : ℝ)
    (ha : 1 ≤ A₀) (hv : 1 ≤ V₀) (hA : A.natDegree ≤ m)
    (da : ∀ i, (A.coeff i).totalDegree ≤ m) (dv : ∀ i, (V.coeff i).totalDegree ≤ n)
    (ca : ∀ i, coeffMass (A.coeff i) ≤ A₀) (cv : ∀ i, coeffMass (V.coeff i) ≤ V₀) :
    (A.resultant V A.natDegree n).totalDegree ≤ 2*m*n ∧
      coeffMass (A.resultant V A.natDegree n) ≤ ((m+n).factorial : ℝ)*A₀^n*V₀^m := by
  obtain ⟨hd,hb⟩ := project_det_raw A V A.natDegree m n A₀ V₀
    (zero_le_one.trans ha) (zero_le_one.trans hv) da dv ca cv
  constructor
  · exact hd.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right n hA) (n*m)).trans_eq
      (by ring))
  · refine hb.trans (mul_le_mul ?_ (pow_le_pow_right₀ hv hA) (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hA n)) (by positivity)

theorem project_det_eight (A V : R[X]) (m : ℕ) (A₀ V₀ : ℝ)
    (ha : 1 ≤ A₀) (hv : 1 ≤ V₀) (hA : A.natDegree ≤ m)
    (da : ∀ i, (A.coeff i).totalDegree ≤ m) (dv : ∀ i, (V.coeff i).totalDegree ≤ 8)
    (ca : ∀ i, coeffMass (A.coeff i) ≤ A₀) (cv : ∀ i, coeffMass (V.coeff i) ≤ V₀) :
    (A.resultant V A.natDegree 8).totalDegree ≤ 16*m ∧
      coeffMass (A.resultant V A.natDegree 8) ≤ ((m+8).factorial : ℝ)*A₀^8*V₀^m := by
  obtain ⟨hd,hb⟩ := project_det A V m 8 A₀ V₀ ha hv hA da dv ca cv
  exact ⟨hd.trans_eq (by ring),hb⟩

#print axioms project_det_eight
end
end Buchi.S2
