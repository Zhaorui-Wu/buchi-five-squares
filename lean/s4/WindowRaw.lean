import SamplingGlobalRows
import WindowRatios

namespace Buchi.S4.Window
noncomputable section
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- For each specialization we only ask for places at which
the stated product formulas and the y bounds can be read. -/
def RawBudget (w : Fin (n^2+1) → k) (Y : ℝ) : Prop :=
  ∀ d : k, d ≠ 0 → ∀ b : ℕ, b ≠ 0 →
    ∃ (ι : Type) (s : Finset ι) (v : ι → AbsoluteValue k ℝ) (a : ι → ℝ) (arch : ι → Bool),
    (∀ i ∈ s, arch i = true → ∀ z : ℤ, v i (z:k) = z.natAbs) ∧
    (∀ i ∈ s, arch i = false → IsNonarchimedean (v i)) ∧
    (∀ i ∈ s, 0 ≤ a i) ∧
    (∑ i ∈ s, a i * (if arch i then (1:ℝ) else 0) = 1) ∧
    (∑ i ∈ s, a i * Real.log (v i d) = 0) ∧
    (∑ i ∈ s, a i * Real.log (v i (b:k)) = 0) ∧
    ∀ j, ∑ i ∈ s, a i * Real.log (max 1 (v i (w j))) ≤ Y

theorem rawBudget {w : Fin (n^2+1) → k} {l : ℝ} (hl : 1 ≤ l)
    (hn : n ≤ 32 * B) (h : RawBudget w ((B:ℝ)^86 * l)) :
    SampleBudget w ((B:ℝ)^88 * l) := by
  have hn' : (n:ℝ)^2 + (B:ℝ)^86 ≤ (B:ℝ)^88 := by
    exact_mod_cast (Nat.add_le_add_right (Nat.pow_le_pow_left hn 2) (B^86)).trans
      (by decide +kernel : (32 * B)^2 + B^86 ≤ B^88)
  have he : Real.log ((n:ℝ)^2 + 1) + (B:ℝ)^86 * l ≤ (B:ℝ)^88 * l := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)^2 + 1 by positivity)
    rw [add_sub_cancel_right] at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hl))
    rw [add_mul]
    exact add_le_add_left (hlog.trans (le_mul_of_one_le_right (by positivity) hl)) _
  intro d hd q
  obtain ⟨_,s,v,a,arch,ha,hu,hnn,hw,hd',hq,hy⟩ := h d hd q.den q.den_nz
  exact samplePlacesOfRowHeight he s v a arch ha hu hnn hw hd' hq hy

#print axioms rawBudget
end
end Buchi.S4.Window
