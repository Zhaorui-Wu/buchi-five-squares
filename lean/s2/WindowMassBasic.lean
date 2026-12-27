import Mathlib

namespace Buchi.S2
open MvPolynomial
noncomputable section

variable {σ : Type} [DecidableEq σ]
local notation "Poly" => MvPolynomial σ ℤ

def coeffMass (P : Poly) := ∑ e ∈ P.support, |(P.coeff e : ℝ)|

omit [DecidableEq σ] in
theorem coeffMass_nonneg (P : Poly) : 0 ≤ coeffMass P :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem coeffMass_on (P : Poly) (s : Finset (σ →₀ ℕ)) :
    ∑ e ∈ s, |(P.coeff e : ℝ)| ≤ coeffMass P := by
  have he : ∑ e ∈ s ∩ P.support, |(P.coeff e : ℝ)| = ∑ e ∈ s, |(P.coeff e : ℝ)| := by
    apply Finset.sum_subset (Finset.inter_subset_left ..)
    intro e he h
    have hn : e ∉ P.support := fun hp => h (Finset.mem_inter.mpr ⟨he,hp⟩)
    simp [notMem_support_iff.mp hn]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right ..)
    (fun _ _ _ => abs_nonneg _)

theorem coeffMass_sub (P Q : Poly) : coeffMass (P-Q) ≤ coeffMass P + coeffMass Q := by
  refine le_trans ?_ (add_le_add (coeffMass_on P (P-Q).support) (coeffMass_on Q (P-Q).support))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [coeff_sub, Int.cast_sub]
  exact abs_sub _ _

theorem coeffMass_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    coeffMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass (f i) := by
  let a := (∑ i ∈ s, f i).support
  refine le_trans ?_ (Finset.sum_le_sum (s := s) (fun i _ => coeffMass_on (f i) a))
  rw [Finset.sum_comm (s := s) (t := a)]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [coeff_sum, Int.cast_sum]
  exact Finset.abs_sum_le_sum_abs _ _

theorem coeffMass_monomial (e : σ →₀ ℕ) (a : ℤ) :
    coeffMass (monomial e a) = |(a : ℝ)| := by
  by_cases h : a = 0 <;> simp [coeffMass, support_monomial, h, coeff_monomial]

theorem coeffMass_mul (P Q : Poly) : coeffMass (P*Q) ≤ coeffMass P * coeffMass Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  refine (coeffMass_sum ..).trans ?_
  rw [coeffMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.mul_sum]
  refine (coeffMass_sum ..).trans ?_
  rw [coeffMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [monomial_mul_monomial, coeffMass_monomial, Int.cast_mul, abs_mul]

theorem coeffMass_one (σ : Type) [DecidableEq σ] : coeffMass (1 : MvPolynomial σ ℤ) = 1 := by
  rw [one_def, coeffMass_monomial, Int.cast_one, abs_one]

theorem coeffMass_pow (P : Poly) (d : ℕ) : coeffMass (P ^ d) ≤ coeffMass P ^ d := by
  induction d with
  | zero => simp [coeffMass_one]
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (coeffMass_mul ..).trans (mul_le_mul_of_nonneg_right ih (coeffMass_nonneg _))

#print axioms coeffMass_pow
end
end Buchi.S2
