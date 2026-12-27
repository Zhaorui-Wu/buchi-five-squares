import Mathlib

/-! A square root of a formal germ costs at most a quadratic extension.
Removing the initial power of X deals with arbitrary orders of vanishing. -/

open IntermediateField Module
namespace Buchi.S4
noncomputable section

variable {k : Type*} [Field k] [CharZero k]

private theorem quadratic_tower (E F : Type*) [Field E] [Field F]
    [Algebra ℚ E] [Algebra ℚ F] [Algebra E F] [IsScalarTower ℚ E F]
    (hd : finrank E F ≤ 2) : finrank ℚ F ≤ 2 * finrank ℚ E := by
  rw [← finrank_mul_finrank ℚ E F,mul_comm]
  exact Nat.mul_le_mul_right _ hd

open Polynomial in
private theorem adjoin_square_root (E : IntermediateField ℚ k) [FiniteDimensional ℚ E]
    (a : k) (h : a ^ 2 ∈ E) :
    ∃ K : IntermediateField ℚ k, E ≤ K ∧ FiniteDimensional ℚ K ∧
      finrank ℚ K ≤ 2 * finrank ℚ E ∧ a ∈ K := by
  let b : E := ⟨a ^ 2,h⟩
  have hm : (X ^ 2 - C b).Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval a (X ^ 2 - C b) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hi : IsIntegral E a := ⟨_,hm,he⟩
  have hd : finrank E E⟮a⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd E a he) hm.ne_zero).trans
      (natDegree_X_pow_sub_C ..).le
  have : FiniteDimensional E E⟮a⟯ := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨E⟮a⟯.restrictScalars ℚ,?_,?_,?_,mem_adjoin_simple_self E a⟩
  · intro x hx
    exact E⟮a⟯.algebraMap_mem ⟨x,hx⟩
  · exact FiniteDimensional.trans ℚ E E⟮a⟯
  · exact quadratic_tower E E⟮a⟯ hd

open PowerSeries

/-- With nonzero constant coefficient, the coefficient of degree n>0
occurs twice in the square, both times multiplied by the constant. -/
theorem germ_recover (E : IntermediateField ℚ k) (f : PowerSeries k)
    (h : ∀ n, coeff n (f ^ 2) ∈ E)
    (hc : coeff 0 f ∈ E) (hn : coeff 0 f ≠ 0) : ∀ n, coeff n f ∈ E := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hc
    | succ n =>
      have hs := h (n+1)
      rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i f * coeff j f),Finset.sum_range_succ,Finset.sum_range_succ'] at hs
      have hmid : ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n+1-(i+1)) f ∈ E := by
        apply E.sum_mem
        intro i hi
        have := Finset.mem_range.mp hi
        exact mul_mem (ih _ (by omega)) (ih _ (by omega))
      have ha : coeff (n+1) f * (2 * coeff 0 f) ∈ E := by
        convert sub_mem hs hmid using 1
        simp only [Nat.sub_zero,Nat.sub_self]
        ring
      have hd : 2 * coeff 0 f ∈ E := by
        rw [two_mul]
        exact add_mem hc hc
      have hd' : (2:k) * coeff 0 f ≠ 0 := mul_ne_zero two_ne_zero hn
      simpa only [mul_div_cancel_right₀ _ hd'] using div_mem ha hd

/-- The whole series lies in the field obtained by adjoining the leading
coefficient, including when the constant term is zero. -/
theorem germQuadratic (E : IntermediateField ℚ k) [FiniteDimensional ℚ E]
    (f : PowerSeries k) (h : ∀ n, coeff n (f ^ 2) ∈ E) :
    ∃ K : IntermediateField ℚ k, E ≤ K ∧ FiniteDimensional ℚ K ∧
      finrank ℚ K ≤ 2 * finrank ℚ E ∧ ∀ n, coeff n f ∈ K := by
  by_cases hf : f = 0
  · refine ⟨E,le_rfl,inferInstance,by omega,fun n => ?_⟩
    rw [hf,map_zero]
    exact zero_mem _
  let g := divXPowOrder f
  have hg (n : ℕ) : coeff n (g ^ 2) ∈ E := by
    unfold g
    rw [← divXPowOrder_pow,coeff_divXPowOrder]
    exact h _
  have hn : coeff 0 g ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf
  have hc : coeff 0 g ^ 2 ∈ E := by
    have ht := hg 0
    rwa [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply] at ht
  obtain ⟨K,hK,hfin,hdeg,ha⟩ := adjoin_square_root E _ hc
  refine ⟨K,hK,hfin,hdeg,fun n => ?_⟩
  have hrec := germ_recover K g (fun n => hK (hg n)) ha hn
  rw [← X_pow_order_mul_divXPowOrder (f := f),coeff_X_pow_mul']
  split
  · exact hrec _
  · exact zero_mem _

#print axioms germQuadratic

/-- Two successive radical layers. All coefficients of both originals
descend to one field; the shift a is already defined over E. -/
theorem germQuartic (E : IntermediateField ℚ k) [FiniteDimensional ℚ E]
    (t w : PowerSeries k) (a : k) (ha : a ∈ E)
    (ht : ∀ n, coeff n (t ^ 2) ∈ E) (hw : w ^ 2 = t - C a) :
    ∃ K : IntermediateField ℚ k, E ≤ K ∧ FiniteDimensional ℚ K ∧
      finrank ℚ K ≤ 4 * finrank ℚ E ∧
      (∀ n, coeff n t ∈ K) ∧ ∀ n, coeff n w ∈ K := by
  obtain ⟨F,hEF,hF,hdF,hcoeff⟩ := germQuadratic E t ht
  have hs (n : ℕ) : coeff n (w ^ 2) ∈ F := by
    rw [hw,map_sub,coeff_C]
    apply sub_mem (hcoeff n)
    split
    · exact hEF ha
    · exact zero_mem _
  obtain ⟨K,hFK,hK,hdK,hcoeff'⟩ := germQuadratic F w hs
  exact ⟨K,hEF.trans hFK,hK,by omega,fun n => hFK (hcoeff n),hcoeff'⟩

#print axioms germQuartic
end
end Buchi.S4
