import SpecializeHouse
open MordellPlaneCurves.Arithmetic.PlaneModel Polynomial
noncomputable section
namespace Buchi.S4.Window.NF
local notation "AA" => AlgebraicNumbers

variable {n d : ℕ} {Y : ℝ} {z : AA}

/-- The same denominator works for any root of the monic polynomial:
multiply its j-th coefficient by d^(n-j), not just by d. -/
theorem integralRoot (c : Fin n → AA) (hc : ∀ j, IsIntegral ℤ ((d:AA) * c j))
    (he : z^n + ∑ j : Fin n, c j * z^j.val = 0) : IsIntegral ℤ ((d:AA) * z) := by
  have hi (j : Fin n) : IsIntegral ℤ ((d:AA)^(n-j.val) * c j) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt j.isLt).ne'
    rw [hk,pow_succ,mul_assoc]
    exact ((isIntegral_natCast d).pow k).mul (hc j)
  let f : Fin n → integralClosure ℤ AA := fun j => ⟨_, hi j⟩
  apply isIntegral_trans (A := integralClosure ℤ AA)
  refine ⟨_,monic_X_pow_add (degree_sum_fin_lt f),?_⟩
  rw [← aeval_def]
  simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C]
  change ((d:AA) * z)^n + ∑ j : Fin n, ((d:AA)^(n-j.val) * c j) * ((d:AA)*z)^j.val = 0
  rw [mul_pow]
  convert congrArg (fun r => (d:AA)^n * r) he using 1
  · simp only [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel j.isLt.le]
  · exact (mul_zero _).symm

/-- An elementary monic root bound, valid simultaneously on all sheets. -/
theorem complexRoot (c : Fin n → ℂ) {w : ℂ} (hY : 0 ≤ Y)
    (hc : ∀ j, ‖c j‖ ≤ Real.exp Y)
    (he : w^n + ∑ j : Fin n, c j * w^j.val = 0) :
    ‖w‖ ≤ Real.exp (n + Y) := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    simp at he
  by_cases hw : ‖w‖ ≤ 1
  · exact hw.trans (Real.one_le_exp_iff.mpr (by positivity))
  have hw' := le_of_not_ge hw
  have hpos := pow_pos (zero_lt_one.trans_le hw') (n-1)
  have ht : ‖w‖ ^ n ≤ ∑ _ : Fin n, Real.exp Y * ‖w‖^(n-1) := by
    rw [← norm_pow,eq_neg_of_add_eq_zero_left he,norm_neg]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hc j) (pow_le_pow_right₀ hw' (by omega)) (by positivity) (by positivity)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at ht
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ Real.exp n by linarith [Real.add_one_le_exp (n:ℝ)]) (Real.exp_pos Y).le)
  apply (mul_le_mul_iff_left₀ hpos).mp
  rwa [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]

#print axioms integralRoot
#print axioms complexRoot
end Buchi.S4.Window.NF
