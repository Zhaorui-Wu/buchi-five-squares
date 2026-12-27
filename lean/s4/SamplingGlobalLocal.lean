import SamplingLocal
open Matrix
noncomputable section
namespace Buchi.S4

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- A finite weighted computation for one denominator and one rational
ratio. The place set is allowed to depend on both: no single finite set
is required to compute heights of all algebraic numbers. -/
structure SamplePlaces (w : Fin (n^2+1) → k) (H : ℝ) (d : k) (q : ℚ) where
  ι : Type
  places : Finset ι
  v : ι → AbsoluteValue k ℝ
  weight : ι → ℝ
  arch : ι → Bool
  weight_nonneg : ∀ p ∈ places, 0 ≤ weight p
  ultra : ∀ p ∈ places, arch p = false → IsNonarchimedean (v p)
  normal : ∑ p ∈ places, weight p * (if arch p then (1:ℝ) else 0) = 1
  formula : ∑ p ∈ places, weight p * Real.log (v p d) = 0
  dominates : Height.logHeight₁ q ≤
    ∑ p ∈ places, weight p * Real.log (max 1 (v p (algebraMap ℚ k q)))
  B : ι → Fin (n^2+1) → ℝ
  bound : ∀ p ∈ places, ∀ i, 1 ≤ B p i ∧ v p (i.val:k) ≤ B p i ∧ v p (w i) ≤ B p i
  row_height : ∀ i, ∑ p ∈ places, weight p * Real.log (B p i) ≤ H

def SampleBudget (w : Fin (n^2+1) → k) (H : ℝ) : Prop :=
  ∀ d : k, d ≠ 0 → ∀ q : ℚ, Nonempty (SamplePlaces w H d q)

omit [CharZero k] in
/-- Local ratio estimate, retaining the denominator term with its sign.
Only the archimedean places incur a factorial. -/
theorem sampleRatioLocal (v : AbsoluteValue k ℝ) (arch : Bool)
    (hu : arch = false → IsNonarchimedean v)
    (w : Fin (n^2+1) → k) (j : SampleIndex n)
    (r : SampleIndex n ↪ Option (Fin (n^2+1)))
    (B : Fin (n^2+1) → ℝ)
    (hb : ∀ i, 1 ≤ B i ∧ v (i.val:k) ≤ B i ∧ v (w i) ≤ B i)
    (i : SampleIndex n) :
    let D := (augmented (sampleMatrix w) j).submatrix r id
    D.det ≠ 0 →
      Real.log (max 1 (v ((D.updateCol i (rhs r)).det / D.det))) + Real.log (v D.det) ≤
        (if arch then (1:ℝ) else 0) * Real.log (Nat.factorial (Fintype.card (SampleIndex n)) : ℝ) +
        n * ∑ l, (r l).elim 0 (fun a => Real.log (B a)) := by
  let D := (augmented (sampleMatrix w) j).submatrix r id
  let N := D.updateCol i (rhs r)
  let f := Nat.factorial (Fintype.card (SampleIndex n))
  let b := fun l => (r l).elim 1 (fun a => B a ^ n)
  intro D' hd
  change Real.log (max 1 (v (N.det / D.det))) + Real.log (v D.det) ≤ _
  have hp : 0 < v D.det := v.pos hd
  have hB (l) : 0 < b l := by
    unfold b
    cases r l with
    | none => exact zero_lt_one
    | some a => exact pow_pos (zero_lt_one.trans_le (hb a).1) _
  have hlog : Real.log (∏ l, b l) = n * ∑ l, (r l).elim 0 (fun a => Real.log (B a)) := by
    rw [Real.log_prod (fun l _ => (hB l).ne'), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold b
    cases r l <;> simp [Real.log_pow]
  have hmaj (M : Matrix (SampleIndex n) (SampleIndex n) k)
      (h : M = D ∨ ∃ a, M = D.updateCol a (rhs r)) :
      v M.det ≤ (if arch then (f:ℝ) else 1) * ∏ l, b l := by
    have h' := sampleMinorBounds v w j r B (fun a => (hb a).1)
      (fun a => (hb a).2.1) (fun a => (hb a).2.2) M h
    cases ha : arch
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact h'.2 (hu ha)
    · exact h'.1
  have hm := max_le (hmaj D (.inl rfl)) (hmaj N (.inr ⟨i,rfl⟩))
  have he : max 1 (v (N.det / D.det)) * v D.det = max (v D.det) (v N.det) := by
    rw [map_div₀, max_mul_of_nonneg _ _ hp.le, one_mul, div_mul_cancel₀ _ hp.ne']
  have hf : 0 < (f:ℝ) := by unfold f; positivity
  have harch : 0 < (if arch then (f:ℝ) else 1) := by split <;> positivity
  rw [← Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' hp.ne', he]
  apply (Real.log_le_log (hp.trans_le (le_max_left _ _)) hm).trans
  rw [Real.log_mul harch.ne' (Finset.prod_pos (fun l _ => hB l)).ne', hlog]
  cases arch <;> simp [f]

#print axioms sampleRatioLocal
end Buchi.S4
