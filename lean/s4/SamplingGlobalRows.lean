import SamplingGlobal
import PlaceBudget
open AlgebraicFunctionFields.V Module IntermediateField MvPolynomial
noncomputable section
namespace Buchi.S4

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The abscissa is an ordinary integer in [0,n²], so only the
archimedean part needs the extra factor n²+1. -/
theorem samplePlacesOfRowHeight {w : Fin (n^2+1) → k} {Y H : ℝ}
    (hH : Real.log ((n:ℝ)^2 + 1) + Y ≤ H)
    {d : k} {q : ℚ} {ι : Type} (s : Finset ι)
    (v : ι → AbsoluteValue k ℝ) (a : ι → ℝ) (arch : ι → Bool)
    (ha : ∀ i ∈ s, arch i = true → ∀ z : ℤ, v i (z:k) = z.natAbs)
    (hu : ∀ i ∈ s, arch i = false → IsNonarchimedean (v i))
    (hn : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∑ i ∈ s, a i * (if arch i then (1:ℝ) else 0) = 1)
    (hd : ∑ i ∈ s, a i * Real.log (v i d) = 0)
    (hq : ∑ i ∈ s, a i * Real.log (v i (q.den:k)) = 0)
    (hy : ∀ j, ∑ i ∈ s, a i * Real.log (max 1 (v i (w j))) ≤ Y) :
    Nonempty (SamplePlaces w H d q) := by
  let C : ℝ := (n:ℝ)^2 + 1
  let b := fun i => if arch i then C else 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (sq_nonneg _)
  have hb (i : ι) : 1 ≤ b i := by unfold b; split <;> first | exact hc | exact le_rfl
  have hx (i : ι) (hi : i ∈ s) (j : Fin (n^2+1)) : v i (j.val:k) ≤ b i := by
    cases h : arch i with
    | false =>
      have hh : v i ((j.val : ℤ) : k) ≤ 1 := (hu i hi h).apply_intCast_le_one
        (map_zero_le (v i) 1) (map_one (v i)) (map_neg_eq_map (v i))
      simpa [b,h] using hh
    | true =>
      have he : v i (j.val:k) = (j.val:ℝ) := by simpa using ha i hi h (j.val : ℤ)
      rw [he]
      have : (j.val:ℝ) < C := by unfold C; exact_mod_cast j.isLt
      simpa [b,h] using this.le
  let B := fun i j => b i * max 1 (v i (w j))
  refine sample_places_of_formula s v a arch ha hu hn hw hd hq B ?_ ?_
  · intro i hi j
    have h₁ : 1 ≤ max 1 (v i (w j)) := le_max_left _ _
    exact ⟨one_le_mul_of_one_le_of_one_le (hb i) h₁,
      (hx i hi j).trans (le_mul_of_one_le_right (zero_le_one.trans (hb i)) h₁),
      (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans h₁) (hb i))⟩
  · intro j
    have he (i : ι) : a i * Real.log (B i j) =
        a i * (if arch i then (1:ℝ) else 0) * Real.log C +
        a i * Real.log (max 1 (v i (w j))) := by
      unfold B
      rw [Real.log_mul (zero_lt_one.trans_le (hb i)).ne'
        (zero_lt_one.trans_le (le_max_left _ _)).ne', mul_add]
      cases h : arch i <;> simp [b,h]
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
    exact (add_le_add_right (hy j) _).trans hH

#print axioms samplePlacesOfRowHeight
end Buchi.S4
