import ParamRelationMatrix

/-! Entrywise coefficient bounds for multiplication by the scaled companion. -/

open Polynomial Buchi.S4
namespace Buchi.S3.Param
variable {n B : ℕ} {X₀ Y : ℝ}

private theorem shift_bound (a : ℤ) (k t : ℕ) (p : ℤ[X])
    (hy : 0 ≤ Y) (hp : ∀ i, |(p.coeff i:ℝ)| ≤ Y) :
    |(((C a * X^k * p).coeff t):ℝ)| ≤ |(a:ℝ)| * Y := by
  rw [mul_assoc,coeff_C_mul,Int.cast_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [coeff_X_pow_mul']
  split
  · exact hp _
  · simpa

private theorem conv_bound {p q : ℤ[X]} (t : ℕ)
    (hd : p.natDegree ≤ B) (hy : 0 ≤ Y)
    (hp : ∀ i, |(p.coeff i:ℝ)| ≤ X₀) (hq : ∀ i, |(q.coeff i:ℝ)| ≤ Y) :
    |((p*q).coeff t:ℝ)| ≤ ((B:ℝ)+1) * (X₀ * Y) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), Finset.sum_mul,
    Polynomial.finsetSum_coeff, Int.cast_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range (B+1), X₀ * Y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (shift_bound (p.coeff i) i t q hy hq).trans
        (mul_le_mul_of_nonneg_right (hp i) hy)
    _ = _ := by simp

private theorem companion_scaled_bound (A : ℤ) (q : Fin n → ℤ[X])
    (hn : n ≤ B) (hx : 1 ≤ X₀) (hA : |(A:ℝ)| ≤ X₀)
    (hq : ∀ i, (q i).natDegree ≤ B) (hc : ∀ i j, |((q i).coeff j:ℝ)| ≤ X₀)
    (i j : Fin n) :
    (planeCompanion (scaledInt A q) i j).natDegree ≤ B ∧
      ∀ t, |((planeCompanion (scaledInt A q) i j).coeff t:ℝ)| ≤ X₀^(B+1) := by
  have h1 := one_le_pow₀ hx (n := B+1)
  rw [planeCompanion, Matrix.of_apply]
  split_ifs
  · rw [scaledInt]
    constructor
    · rw [natDegree_neg]
      exact natDegree_mul_le.trans (by simpa using hq i)
    intro t
    rw [coeff_neg, coeff_C_mul, Int.cast_neg, abs_neg, Int.cast_mul, Int.cast_pow,
      abs_mul, abs_pow, pow_succ]
    have h := (pow_le_pow_left₀ (abs_nonneg _) hA (n-i.val-1)).trans
      (pow_le_pow_right₀ hx (show n-i.val-1 ≤ B by omega))
    exact mul_le_mul h (hc i t) (abs_nonneg _) (zero_le_one.trans (one_le_pow₀ hx))
  · refine ⟨by simp,fun t => ?_⟩
    rw [coeff_one]
    split <;> simp <;> linarith
  · exact ⟨by simp,fun t => by simp; linarith⟩

theorem relation_power (A : ℤ) (q : Fin n → ℤ[X])
    (hn : n ≤ B) (hx : 1 ≤ X₀) (hA : |(A:ℝ)| ≤ X₀)
    (hq : ∀ i, (q i).natDegree ≤ B) (hc : ∀ i j, |((q i).coeff j:ℝ)| ≤ X₀)
    (k : ℕ) (i j : Fin n) (t : ℕ) :
    |((((planeCompanion (scaledInt A q))^k) i j).coeff t:ℝ)| ≤
      (((B:ℝ)+1) * (((B:ℝ)+1) * X₀^(B+1)))^k := by
  have hx₀ := zero_le_one.trans hx
  induction k generalizing i t with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split
    · rw [coeff_one]
      split <;> simp
    · simp
  | succ k ih =>
    let Z := ((B:ℝ)+1) * (((B:ℝ)+1) * X₀^(B+1))
    let H := ((B:ℝ)+1) * (X₀^(B+1)*Z^k)
    have hH : 0 ≤ H := by unfold H Z; positivity
    rw [pow_succ',Matrix.mul_apply,Polynomial.finsetSum_coeff,Int.cast_sum]
    calc
      _ ≤ ∑ _u : Fin n, H := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        obtain ⟨hd,hc'⟩ := companion_scaled_bound A q hn hx hA hq hc i u
        exact conv_bound t hd (show 0 ≤ Z^k by unfold Z; positivity) hc' (ih u)
      _ = (n:ℝ)*H := by simp
      _ ≤ ((B:ℝ)+1)*H := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)) hH
      _ = Z^(k+1) := by rw [pow_succ']; unfold H Z; ring

theorem relation_term (A : ℤ) (q : Fin n → ℤ[X])
    (hn : n ≤ B) (hx : 1 ≤ X₀) (hA : |(A:ℝ)| ≤ X₀)
    (hq : ∀ i, (q i).natDegree ≤ B) (hc : ∀ i j, |((q i).coeff j:ℝ)| ≤ X₀)
    (c : ℤ) (m : ℕ) {k d : ℕ} (hk : k ≤ d) (i j : Fin n) (t : ℕ) :
    |(((C (c * A^(d-k)) * X^m *
      (((planeCompanion (scaledInt A q))^k) i j)).coeff t):ℝ)| ≤
      |(c:ℝ)| * (X₀^d * (((B:ℝ)+1) * (((B:ℝ)+1) * X₀^(B+1)))^d) := by
  have hB : 1 ≤ (B:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hz := one_le_mul_of_one_le_of_one_le hB
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (n := B+1) hx))
  apply (shift_bound _ _ _ _ (zero_le_one.trans (one_le_pow₀ hz))
    (relation_power A q hn hx hA hq hc k i j)).trans
  rw [Int.cast_mul,Int.cast_pow,abs_mul,abs_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hA _).trans
      (pow_le_pow_right₀ hx (Nat.sub_le d k))) (pow_le_pow_right₀ hz hk)
      (zero_le_one.trans (one_le_pow₀ hz)) (zero_le_one.trans (one_le_pow₀ hx))) (abs_nonneg _)

#print axioms relation_term
end Buchi.S3.Param
