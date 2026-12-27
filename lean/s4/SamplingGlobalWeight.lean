import SamplingGlobalLocal
open Matrix
noncomputable section
namespace Buchi.S4

variable {k : Type} [Field k] [CharZero k] {n : ℕ}
    {w : Fin (n^2+1) → k} {H : ℝ} {q : ℚ}

/-- Summing the local ratios cancels the logarithm of the common
denominator. Each selected sample row contributes at most nH, while the
archimedean factorial is charged once in total. -/
theorem sampleRatioHeight (hH : 0 ≤ H) (hrows : SampleBudget w H)
    (j : SampleIndex n) (r : SampleIndex n ↪ Option (Fin (n^2+1)))
    (i : SampleIndex n) :
    let D := (augmented (sampleMatrix w) j).submatrix r id
    D.det ≠ 0 → algebraMap ℚ k q = (D.updateCol i (rhs r)).det / D.det →
      Height.logHeight₁ q ≤ Real.log (Nat.factorial (Fintype.card (SampleIndex n)) : ℝ) +
        (Fintype.card (SampleIndex n) : ℝ) * n * H := by
  intro D hd hq
  obtain ⟨P⟩ := hrows D.det hd q
  let m := Fintype.card (SampleIndex n)
  let C := Real.log (Nat.factorial m : ℝ)
  let b := fun p l => (r l).elim 0 (fun a => Real.log (P.B p a))
  have hb (l : SampleIndex n) : ∑ p ∈ P.places, P.weight p * b p l ≤ H := by
    unfold b
    cases r l with
    | none => simpa using hH
    | some a => exact P.row_height a
  have hloc (p : P.ι) (hp : p ∈ P.places) :
      Real.log (max 1 (P.v p (algebraMap ℚ k q))) + Real.log (P.v p D.det) ≤
        (if P.arch p then (1:ℝ) else 0) * C + n * ∑ l, b p l := by
    rw [hq]
    exact sampleRatioLocal (P.v p) (P.arch p) (P.ultra p hp)
      w j r (P.B p) (P.bound p hp) i hd
  have h := Finset.sum_le_sum (s := P.places) fun p hp =>
    mul_le_mul_of_nonneg_left (hloc p hp) (P.weight_nonneg p hp)
  simp only [mul_add, Finset.sum_add_distrib, P.formula, add_zero] at h
  apply P.dominates.trans (h.trans _)
  have harch : (∑ p ∈ P.places, P.weight p *
      ((if P.arch p then (1:ℝ) else 0) * C)) = C := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, P.normal, one_mul]
  rw [harch]
  apply add_le_add_right
  calc
    _ = (n:ℝ) * ∑ l, ∑ p ∈ P.places, P.weight p * b p l := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ (n:ℝ) * ∑ _l : SampleIndex n, H :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hb l)) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

#print axioms sampleRatioHeight
end Buchi.S4
