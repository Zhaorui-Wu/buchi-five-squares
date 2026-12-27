import PrimitiveBudget

namespace Buchi.S4.Window

variable {k : Type} [Field k] {A G : Type} [Fintype G] {n : ℕ}

/-- Trace summation preserves the *same* majorant for every member of the
family, with one factor of the group order only at infinite places. -/
theorem SynchronizedRaw.traceSum {w : (A × G) → Fin (n^2+1) → k} {Y Y' : ℝ}
    (h : SynchronizedRaw w Y) (hY : Real.log (Fintype.card G : ℝ) + Y ≤ Y') :
    SynchronizedRaw (fun r j => ∑ g : G, w (r,g) j) Y' := by
  let m : ℝ := max 1 (Fintype.card G : ℝ)
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : Real.log m = Real.log (Fintype.card G : ℝ) := by
    by_cases hg : Fintype.card G = 0
    · simp [m,hg]
    · have hg' : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hg)
      rw [show m = _ from max_eq_right hg']
  intro d hd b hb
  obtain ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',hy⟩ := h d hd b hb
  refine ⟨ι,s,v,a,arch,ha,hu,hn,hw,hd',hb',fun j => ?_⟩
  obtain ⟨T,hT,hv,ht⟩ := hy j
  let f : ι → ℝ := fun i => if arch i then m else 1
  have hf (i : ι) : 1 ≤ f i := by unfold f; split <;> first | exact hm | exact le_rfl
  refine ⟨fun i => f i * T i, fun i hi => one_le_mul_of_one_le_of_one_le (hf i) (hT i hi),
    ?_, ?_⟩
  · intro i hi r
    have ht' := zero_le_one.trans (hT i hi)
    cases he : arch i with
    | false =>
      simp only [f,he,Bool.false_eq_true,↓reduceIte,one_mul]
      cases isEmpty_or_nonempty G with
      | inl hG => simpa using ht'
      | inr hG => exact (hu i hi he).apply_sum_univ_le.trans (ciSup_le fun g => hv i hi (r,g))
    | true =>
      simp only [f,he,↓reduceIte]
      refine ((v i).sum_le _ _).trans ((Finset.sum_le_sum fun g _ => hv i hi (r,g)).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht'
  · have he (i : ι) (hi : i ∈ s) : a i * Real.log (f i * T i) =
        a i * (if arch i then (1:ℝ) else 0) * Real.log m + a i * Real.log (T i) := by
      rw [Real.log_mul (zero_lt_one.trans_le (hf i)).ne' (zero_lt_one.trans_le (hT i hi)).ne',
        mul_add]
      cases e : arch i <;> simp [f,e]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, hm']
    exact (add_le_add_right ht _).trans hY

theorem traceBudget [CharZero k] (w : (A × G) → Fin (n^2+1) → k) {l : ℝ}
    (hl : 1 ≤ l) (hg : Real.log (Fintype.card G : ℝ) ≤ (B:ℝ)^4)
    (h : SynchronizedRaw w ((B:ℝ)^84 * l)) :
    SynchronizedRaw (fun r j => ∑ g : G, w (r,g) j) ((B:ℝ)^85 * l) := by
  have hb : (B:ℝ)^4 + (B:ℝ)^84 ≤ (B:ℝ)^85 := by
    exact_mod_cast (by decide +kernel : B^4 + B^84 ≤ B^85)
  apply h.traceSum
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl))
  rw [add_mul]
  exact add_le_add_left (hg.trans (le_mul_of_one_le_right (by positivity) hl)) _

#print axioms traceBudget
end Buchi.S4.Window
