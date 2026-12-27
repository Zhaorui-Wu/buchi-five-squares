import WindowFromSamples

namespace Buchi.S4.Window

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Type}

/-- RawBudget for a family of samples, with one common majorant T at
each sample, not a separate global budget for every generator. The
family may be infinite; finiteness is needed only after selection. -/
def SynchronizedRaw (w : A → Fin (n^2+1) → k) (Y : ℝ) : Prop :=
  ∀ d : k, d ≠ 0 → ∀ b : ℕ, b ≠ 0 →
    ∃ (ι : Type) (s : Finset ι) (v : ι → AbsoluteValue k ℝ) (a : ι → ℝ) (arch : ι → Bool),
    (∀ i ∈ s, arch i = true → ∀ z : ℤ, v i (z:k) = z.natAbs) ∧
    (∀ i ∈ s, arch i = false → IsNonarchimedean (v i)) ∧
    (∀ i ∈ s, 0 ≤ a i) ∧
    (∑ i ∈ s, a i * (if arch i then (1:ℝ) else 0) = 1) ∧
    (∑ i ∈ s, a i * Real.log (v i d) = 0) ∧
    (∑ i ∈ s, a i * Real.log (v i (b:k)) = 0) ∧
    ∀ j, ∃ T : ι → ℝ, (∀ i ∈ s, 1 ≤ T i) ∧ (∀ i ∈ s, ∀ r, v i (w r j) ≤ T i) ∧
      ∑ i ∈ s, a i * Real.log (T i) ≤ Y

omit [CharZero k] in
theorem SynchronizedRaw.reindex {A' : Type} {w : A → Fin (n^2+1) → k} {Y : ℝ}
    (h : SynchronizedRaw w Y) (f : A' → A) :
    SynchronizedRaw (fun r => w (f r)) Y := by
  intro d hd b hb
  obtain ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',hy⟩ := h d hd b hb
  refine ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',fun j => ?_⟩
  obtain ⟨T,hT,hv,ht⟩ := hy j
  exact ⟨T,hT,fun i hi r => hv i hi (f r),ht⟩

variable [Fintype A]

omit [CharZero k] in
/-- Keep the same local bound at nonarchimedean places. At infinity
charge one factor m for the number of terms and another for coefficients. -/
private theorem localSum (v : AbsoluteValue k ℝ) (arch : Bool)
    (ha : arch = true → ∀ z : ℤ, v (z:k) = z.natAbs)
    (hu : arch = false → IsNonarchimedean v) {T : ℝ} (ht : 1 ≤ T)
    (w : A → k) (hw : ∀ i, v (w i) ≤ T) (c : A → ℕ)
    {m : ℕ} (hm : 1 ≤ m) (hA : Fintype.card A ≤ m) (hc : ∀ i, c i ≤ m) :
    max 1 (v (∑ i, (c i : k) * w i)) ≤ (if arch then (m : ℝ)^2 else 1) * T := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht' := zero_le_one.trans ht
  cases he : arch with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    apply max_le ht
    cases isEmpty_or_nonempty A with
    | inl h => simpa using ht'
    | inr h =>
      apply (hu he).apply_sum_univ_le.trans
      apply ciSup_le
      intro i
      rw [map_mul]
      have hz : v (c i : k) ≤ 1 := by
        have hz' : v ((c i : ℤ) : k) ≤ 1 := (hu he).apply_intCast_le_one
          (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
        simpa using hz'
      exact (mul_le_of_le_one_left (v.nonneg _) hz).trans (hw i)
  | true =>
    simp only [↓reduceIte]
    apply max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm') ht)
    have hterm (i : A) : v ((c i : k) * w i) ≤ m * T := by
      have hc' : v (c i : k) = (c i : ℝ) := by simpa using ha he (c i : ℤ)
      rw [map_mul, hc']
      exact mul_le_mul (Nat.cast_le.mpr (hc i)) (hw i) (v.nonneg _) (Nat.cast_nonneg _)
    refine (v.sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (by positivity)

/-- The logarithmic height loss is at most 2 log m, regardless of how
many places occur in the chosen finite product formulas. -/
theorem SynchronizedRaw.weightedSum {w : A → Fin (n^2+1) → k} {Y : ℝ}
    (h : SynchronizedRaw w Y) (c : A → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hA : Fintype.card A ≤ m) (hc : ∀ i, c i ≤ m) :
    RawBudget (fun j => ∑ i, (c i : k) * w i j) (2 * Real.log m + Y) := by
  intro d hd b hb
  obtain ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',hy⟩ := h d hd b hb
  refine ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',fun j => ?_⟩
  obtain ⟨T,hT,hv,ht⟩ := hy j
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlocal (i : ι) (hi : i ∈ s) :
      a i * Real.log (max 1 (v i (∑ r, (c r : k) * w r j))) ≤
        a i * (if arch i then (1:ℝ) else 0) * (2 * Real.log m) + a i * Real.log (T i) := by
    have hbound := localSum (v i) (arch i) (ha i hi) (hu i hi) (hT i hi)
      (fun r => w r j) (hv i hi) c hm hA hc
    apply (mul_le_mul_of_nonneg_left (Real.log_le_log
      (zero_lt_one.trans_le (le_max_left _ _)) hbound) (hn i hi)).trans
    cases e : arch i with
    | false => simp
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, Real.log_mul
        (pow_ne_zero 2 (zero_lt_one.trans_le hm').ne') (zero_lt_one.trans_le (hT i hi)).ne',
        Real.log_pow, mul_add, mul_one]
      norm_num
  refine (Finset.sum_le_sum hlocal).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  exact add_le_add_right ht _

/-- Transfer the common sample bound through the finite choice of small
coefficients used to make a primitive generator. -/
theorem primitiveBudget (w : A → Fin (n^2+1) → k) (c : A → ℕ)
    (hn : n ≤ 32 * B) (ha : Fintype.card A ≤ n^2) (hc : ∀ i, c i ≤ n^2 + 1)
    {l : ℝ} (hl : 1 ≤ l) (h : SynchronizedRaw w ((B:ℝ)^85 * l)) :
    RawBudget (fun j => ∑ i, (c i : k) * w i j) ((B:ℝ)^86 * l) := by
  have hn' : 2 * (n:ℝ)^2 + (B:ℝ)^85 ≤ (B:ℝ)^86 := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2))
      (B^85)).trans (by decide +kernel : 2 * (32 * B)^2 + B^85 ≤ B^86)
  have he : 2 * Real.log (↑(n^2+1 : ℕ) : ℝ) + (B:ℝ)^85 * l ≤ (B:ℝ)^86 * l := by
    push_cast
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)^2 + 1 by positivity)
    rw [add_sub_cancel_right] at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hl))
    rw [add_mul]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hl)) _
  intro d hd b hb
  obtain ⟨ι,s,v,a,arch,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    h.weightedSum c (by omega : 1 ≤ n^2 + 1) (by omega) hc d hd b hb
  exact ⟨ι,s,v,a,arch,h₁,h₂,h₃,h₄,h₅,h₆,fun j => (h₇ j).trans he⟩

#print axioms primitiveBudget
end Buchi.S4.Window
