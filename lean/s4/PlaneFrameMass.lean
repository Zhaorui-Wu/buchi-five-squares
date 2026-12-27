import PlaneFrame
import WindowMass

open MvPolynomial Buchi.S2
namespace Buchi.S4
noncomputable section
local notation "Poly" => MvPolynomial (Fin 2) ℤ

private theorem frame_mass_monomial (t : ℕ) (d : Fin 2 →₀ ℕ) (c : ℤ) :
    coeffMass (planeFrame t (monomial d c)) ≤ |(c:ℝ)| * (1+(t:ℝ))^d 1 := by
  let Q : Poly := X 1 - (t:Poly)*X 0
  have hx (i : Fin 2) : coeffMass (X i) = 1 := by
    rw [X, coeffMass_monomial, Int.cast_one, abs_one]
  have hq : coeffMass Q ≤ 1 + (t:ℝ) := by
    refine (coeffMass_sub ..).trans (add_le_add (hx 1).le ((coeffMass_mul ..).trans ?_))
    rw [hx,mul_one,show (t:Poly) = C (t:ℤ) by simp,C_apply,coeffMass_monomial]
    simp
  let f : Fin 2 → Poly := ![X 0,Q]
  have hprod : ∏ i ∈ d.support, f i ^ d i = X 0 ^ d 0 * Q ^ d 1 := by
    change d.prod (fun i n => f i ^ n) = _
    rw [Finsupp.prod_pow,Fin.prod_univ_two]
    rfl
  rw [planeFrame,bind₁_monomial]
  change coeffMass (C c * ∏ i ∈ d.support, f i ^ d i) ≤ _
  rw [hprod]
  refine (coeffMass_mul ..).trans ?_
  rw [C_apply,coeffMass_monomial]
  refine mul_le_mul_of_nonneg_left ((coeffMass_mul ..).trans ?_) (abs_nonneg _)
  have hx' : coeffMass (X (0 : Fin 2) ^ d 0) ≤ 1 := by
    refine (coeffMass_pow ..).trans ?_
    rw [hx,one_pow]
  have hy : coeffMass (Q ^ d 1) ≤ (1 + (t:ℝ)) ^ d 1 :=
    (coeffMass_pow ..).trans (pow_le_pow_left₀ (coeffMass_nonneg _) hq _)
  exact (mul_le_mul hx' hy (coeffMass_nonneg _) zero_le_one).trans (one_mul _).le

private theorem frame_size (B : ℕ) :
    ((B:ℝ)+1)^2 * ((B:ℝ)+2)^B ≤ Real.exp (3*(B:ℝ)^2) := by
  by_cases h : B = 1
  · subst B
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      simpa using Real.exp_nat_mul 1 3
    norm_num
    rw [h3]
    exact (show (12:ℝ) ≤ 2.7182818283 ^ 3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  have h2 : (B:ℝ) + 2 ≤ Real.exp ((B:ℝ)+1) := by
    linarith [Real.add_one_le_exp ((B:ℝ)+1)]
  calc
    _ ≤ Real.exp (B:ℝ) ^ 2 * Real.exp ((B:ℝ)+1) ^ B :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
        (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      have hh : (B:ℝ) = 0 ∨ 2 ≤ (B:ℝ) := by exact_mod_cast (show B = 0 ∨ 2 ≤ B by omega)
      rcases hh with hh | hh
      · norm_num [hh]
      · push_cast
        nlinarith

theorem planeFrame_mass (F : Poly) (B : ℕ) (l : ℝ) (hd : F.totalDegree ≤ B)
    (hc : ∀ e, |(F.coeff e:ℝ)| ≤ Real.exp l) (t : ℕ) (ht : t ≤ F.totalDegree+1) :
    coeffMass (planeFrame t F) ≤ Real.exp (l+3*(B:ℝ)^2) := by
  have he : planeFrame t F =
      ∑ e ∈ F.support, planeFrame t (monomial e (F.coeff e)) := by
    unfold planeFrame
    conv_lhs => rw [F.as_sum,map_sum]
  rw [he]
  refine (coeffMass_sum ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ F.support, Real.exp l * ((B:ℝ)+2)^B := by
      apply Finset.sum_le_sum
      intro e h
      have h₁ := degreeOf_le_iff.mp ((degreeOf_le_totalDegree F 1).trans hd) e h
      have h₂ : 1+(t:ℝ) ≤ (B:ℝ)+2 := by exact_mod_cast (show 1+t ≤ B+2 by omega)
      exact (frame_mass_monomial t e _).trans (mul_le_mul (hc e)
        ((pow_le_pow_left₀ (by positivity) h₂ _).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) B]) h₁))
        (by positivity) (Real.exp_pos l).le)
    _ ≤ ((B:ℝ)+1)^2 * (Real.exp l * ((B:ℝ)+2)^B) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast window_card F B hd) (by positivity)
    _ ≤ _ := by
      rw [Real.exp_add,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (frame_size B) (Real.exp_pos _).le

theorem planeFrame_height (F : Poly) (B : ℕ) (l : ℝ) (hd : F.totalDegree ≤ B)
    (hc : ∀ e, |(F.coeff e:ℝ)| ≤ Real.exp l) (t : ℕ) (ht : t ≤ F.totalDegree+1) (e) :
    |((planeFrame t F).coeff e:ℝ)| ≤ Real.exp (l+3*(B:ℝ)^2) := by
  have h := coeffMass_on (planeFrame t F) {e}
  rw [Finset.sum_singleton] at h
  exact h.trans (planeFrame_mass F B l hd hc t ht)

#print axioms planeFrame_height
end
end Buchi.S4
