import XiaoRank

/-! Strict positivity and integrality in the linear system of Xiao §7.2.
The five singleton data h and ten pair weights q remain fixed during
denominator clearing. No original factorization or gcd conditions are imposed. -/

open Matrix
open scoped nonZeroDivisors
namespace Buchi.Xiao
noncomputable section

def signedH (h : Fin 5 → ℚ) (i : Fin 5) := (-1 : ℚ)^i.val * h i

def weightP (h : Fin 5 → ℚ) (i : Fin 5) := (Nat.choose 4 i.val : ℚ) / h i

private def lo : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
private def hi : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

def pairK (h : Fin 5 → ℚ) (l : Fin 10) :=
  weightP h (lo l) * weightP h (hi l) * (((hi l).val : ℚ) - (lo l).val)

private theorem pairK_pos {h : Fin 5 → ℚ} (hh : ∀ i, 0 < h i) (l : Fin 10) :
    0 < pairK h l := by
  have hp (i : Fin 5) : 0 < weightP h i :=
    div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)) (hh i)
  have hlt : ∀ l, (lo l).val < (hi l).val := by decide
  exact mul_pos (mul_pos (hp _) (hp _)) (sub_pos.mpr (by exact_mod_cast hlt l))

private theorem fourth_difference (x : ℚ) {d : ℕ} (hd : d ≤ 1) :
    ∑ j : Fin 5, (-1 : ℚ)^j.val * Nat.choose 4 j.val *
      ((j.val : ℚ) - x) * (j.val : ℚ)^d = 0 := by
  interval_cases d <;> norm_num [Fin.sum_univ_succ, Nat.choose] <;> ring

private theorem clear_positive {x : Fin 10 → ℚ} (hx : ∀ i, 0 < x i) :
    ∃ (z : Fin 10 → ℤ) (D : ℤ), 0 < D ∧ (∀ i, 0 < z i) ∧
      ∀ i, (z i : ℚ) = D * x i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ x
  have hd : 0 < |b.val| := abs_pos.mpr (nonZeroDivisors.ne_zero b.property)
  have h (i : Fin 10) : ∃ c : ℤ, (c : ℚ) = (b.val : ℚ) * x i := by
    obtain ⟨c,hc⟩ := hb i
    exact ⟨c,by simpa only [eq_intCast,zsmul_eq_mul] using hc⟩
  choose w hw using h
  have he (i : Fin 10) : (↑|w i| : ℚ) = (↑|b.val| : ℚ) * x i := by
    rw [Int.cast_abs,hw,abs_mul,abs_of_pos (hx i),Int.cast_abs]
  refine ⟨fun i => |w i|,|b.val|,hd,fun i => ?_,he⟩
  have hi : 0 < (↑|w i| : ℚ) := (he i).symm ▸ mul_pos (by exact_mod_cast hd) (hx i)
  exact_mod_cast hi

theorem skew_pairK (h : Fin 5 → ℚ) (i j : Fin 5) :
    skew (pairK h) i j = weightP h i * weightP h j * ((j.val : ℚ) - i.val) := by
  fin_cases i <;> fin_cases j <;> norm_num [skew,pairK,lo,hi] <;> ring

private theorem skew_annihilates {h : Fin 5 → ℚ} (hh : ∀ i, 0 < h i)
    {d : ℕ} (hd : d ≤ 1) :
    skew (pairK h) *ᵥ (fun i => (i.val : ℚ)^d * signedH h i) = 0 := by
  funext i
  change ∑ j, skew (pairK h) i j * ((j.val : ℚ)^d * signedH h j) = 0
  rw [← mul_zero (weightP h i),← fourth_difference (i.val : ℚ) hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (Nat.choose 4 j.val : ℚ) = weightP h j * h j :=
    (div_mul_cancel₀ _ (hh j).ne').symm
  rw [skew_pairK,signedH,hc]
  ring

/-- The alternating matrix defined by p_i p_j (j-i) kills the signed
singleton vector and its product with the diagonal of the five marks. -/
theorem pairK_kernel {h : Fin 5 → ℚ} (hh : ∀ i, 0 < h i) :
    A (signedH h) *ᵥ pairK h = 0 := by
  rw [A_mulVec_eq_zero]
  constructor
  · simpa using skew_annihilates hh (Nat.zero_le 1)
  · simpa using skew_annihilates hh (le_refl 1)

/-- Divide the ten entries by their individual positive pair weights. -/
theorem rational_kernel {h : Fin 5 → ℚ} {q : Fin 10 → ℚ}
    (hh : ∀ i, 0 < h i) (hq : ∀ l, 0 < q l) :
    ∃ t : Fin 10 → ℚ, (∀ l, 0 < t l) ∧
      A (signedH h) *ᵥ (fun l => q l * t l) = 0 := by
  refine ⟨fun l => pairK h l / q l,fun l => div_pos (pairK_pos hh l) (hq l),?_⟩
  have he : (fun l => q l * (pairK h l / q l)) = pairK h :=
    funext fun l => mul_div_cancel₀ _ (hq l).ne'
  rw [he,pairK_kernel hh]

/-- Clearing a single positive common denominator preserves all ten
linear equations without changing the prescribed singleton data. -/
theorem integral_kernel {h : Fin 5 → ℚ} {q : Fin 10 → ℚ}
    (hh : ∀ i, 0 < h i) (hq : ∀ l, 0 < q l) :
    ∃ z : Fin 10 → ℤ, (∀ l, 0 < z l) ∧
      A (signedH h) *ᵥ (fun l => q l * z l) = 0 := by
  obtain ⟨t,ht,he⟩ := rational_kernel hh hq
  obtain ⟨z,D,_,hz,hD⟩ := clear_positive ht
  refine ⟨z,hz,?_⟩
  have hv : (fun l => q l * (z l : ℚ)) = (D : ℚ) • (fun l => q l * t l) := by
    funext l
    rw [Pi.smul_apply, smul_eq_mul,hD]
    ring
  rw [hv,mulVec_smul,he,smul_zero]

#print axioms integral_kernel

end
end Buchi.Xiao
