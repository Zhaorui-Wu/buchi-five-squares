import Mathlib

open MvPolynomial
open scoped Ring

namespace Buchi.S4
noncomputable section

local notation "A" => PowerSeries ℚ
private abbrev xIdeal : Ideal A := Ideal.span {PowerSeries.X}
local notation "J" => xIdeal

private theorem mem_X (u : A) : u ∈ J ↔ PowerSeries.constantCoeff u = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- Newton correction at an arbitrary approximation; the equation need
not be monic in the variable being lifted. -/
private def correction (f : Polynomial A) (u : A) : A :=
  -(f.eval u * (f.derivative.eval u)⁻¹ʳ)

private theorem correction_mem (f : Polynomial A) (u : A) (n : ℕ)
    (hu : f.eval u ∈ J^(n+1)) : correction f u ∈ J^(n+1) :=
  (J^(n+1)).neg_mem ((J^(n+1)).mul_mem_right _ hu)

private theorem newton_step (f : Polynomial A) (u : A) (n : ℕ)
    (hu : f.eval u ∈ J^(n+1)) (hd : IsUnit (f.derivative.eval u)) :
    f.eval (u + correction f u) ∈ J^(n+2) := by
  have hc : f.derivative.eval u * correction f u = -f.eval u := by
    rw [correction, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ hd, mul_one]
  obtain ⟨c,hc'⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f u (correction f u)
  rw [← hc', hc, add_assoc, neg_add_cancel, add_zero]
  apply Ideal.mul_mem_left
  have hm := correction_mem f u n hu
  rw [sq, pow_succ J (n+1)]
  exact Ideal.mul_mem_mul hm (Ideal.pow_le_self (Nat.succ_ne_zero n) hm)

/-- Lift a simple residual zero through the powers of (X). -/
private theorem lift_root (f : Polynomial A) (a : A)
    (he : PowerSeries.constantCoeff (f.eval a) = 0)
    (hd : PowerSeries.constantCoeff (f.derivative.eval a) ≠ 0) :
    ∃ s : A, PowerSeries.constantCoeff s = PowerSeries.constantCoeff a ∧ f.eval s = 0 := by
  let u : ℕ → A := fun n => Nat.recOn n a (fun _ x => x + correction f x)
  have hu (n : ℕ) : u (n+1) = u n + correction f (u n) := rfl
  have hi (n : ℕ) : u n ≡ a [SMOD J] ∧ f.eval (u n) ∈ J^(n+1) := by
    induction n with
    | zero =>
      refine ⟨SModEq.rfl, ?_⟩
      rw [zero_add, pow_one]
      exact (mem_X _).mpr he
    | succ n ih =>
      have hd' := SModEq.sub_mem.mp (ih.1.eval f.derivative)
      rw [mem_X, map_sub, sub_eq_zero] at hd'
      have hunit : IsUnit (f.derivative.eval (u n)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hd']
        exact isUnit_iff_ne_zero.mpr hd
      rw [hu]
      refine ⟨?_, newton_step f (u n) n ih.2 hunit⟩
      have hc := Ideal.pow_le_self (Nat.succ_ne_zero n) (correction_mem f (u n) n ih.2)
      exact (ih.1.add (SModEq.zero.mpr hc)).trans (by rw [add_zero])
  have hcauchy : ∀ m n : ℕ, m ≤ n → u m ≡ u n [SMOD (J^m • ⊤ : Ideal A)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ n hn ih =>
      apply ih.trans
      rw [hu]
      have hdif : correction f (u n) ∈ J^m :=
        Ideal.pow_le_pow_right (Nat.le_succ_of_le hn) (correction_mem f _ n (hi n).2)
      simpa only [add_zero] using
        (SModEq.rfl (x := u n)).add (SModEq.zero.mpr hdif).symm
  obtain ⟨s,hs⟩ := IsPrecomplete.prec' (I := J) u (hcauchy _ _)
  refine ⟨s, ?_, ?_⟩
  · have hs₁ := hs 1
    rw [pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at hs₁
    have ha := SModEq.sub_mem.mp (hs₁.symm.trans (hi 1).1)
    rwa [mem_X, map_sub, sub_eq_zero] at ha
  · apply IsHausdorff.haus' (I := J)
    intro n
    have hn := hs n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at hn ⊢
    exact (hn.symm.eval f).trans (SModEq.zero.mpr
      (Ideal.pow_le_pow_right (Nat.le_succ n) (hi n).2))


/-- Keep the first coordinate as a polynomial variable, and put the
chosen second coordinate into its coefficient ring. -/
private def planePoly (t : A) : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial A :=
  aeval ![Polynomial.X, Polynomial.C t]

private theorem plane_eval (s t : A) (F : MvPolynomial (Fin 2) ℤ) :
    Polynomial.eval s (planePoly t F) = aeval ![s,t] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planePoly]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X]
    fin_cases i <;> simp [planePoly]

private theorem plane_deriv (t : A) (F : MvPolynomial (Fin 2) ℤ) :
    Polynomial.derivative (planePoly t F) = planePoly t (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planePoly]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.derivative_mul, hf, pderiv_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [planePoly]

private theorem plane_const (x z : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    PowerSeries.constantCoeff (aeval ![PowerSeries.C (x : ℚ),
      PowerSeries.C (z : ℚ) + PowerSeries.X] F) = ((eval ![x,z] F : ℤ) : ℚ) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, Int.cast_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, Int.cast_mul, aeval_X, eval_X]
    fin_cases i <;> simp

/-- A simple first-coordinate root gives a rational formal branch, with
the second coordinate translated by the uniformizer. -/
theorem plane_implicit (F : MvPolynomial (Fin 2) ℤ) (x z : ℤ)
    (he : eval ![x,z] F = 0) (hd : eval ![x,z] (pderiv 0 F) ≠ 0) :
    ∃ s : PowerSeries ℚ, PowerSeries.constantCoeff s = (x:ℚ) ∧
      aeval ![s, PowerSeries.C (z:ℚ) + PowerSeries.X] F = 0 := by
  let a : A := PowerSeries.C (x : ℚ)
  let t : A := PowerSeries.C (z : ℚ) + PowerSeries.X
  have he' : PowerSeries.constantCoeff (Polynomial.eval a (planePoly t F)) = 0 := by
    rw [plane_eval]
    exact (plane_const x z F).trans (by rw [he, Int.cast_zero])
  have hd' : PowerSeries.constantCoeff
      (Polynomial.eval a (Polynomial.derivative (planePoly t F))) ≠ 0 := by
    rw [plane_deriv, plane_eval]
    exact ne_of_eq_of_ne (plane_const x z _) (by exact_mod_cast hd)
  obtain ⟨s,hs,hf⟩ := lift_root _ _ he' hd'
  rw [plane_eval] at hf
  exact ⟨s, hs.trans (PowerSeries.constantCoeff_C _), hf⟩

#print axioms plane_implicit

end
end Buchi.S4
