import Mathlib

open Filter
open scoped Topology
namespace Buchi.S2

private theorem scaled_zero (a : ℝ) :
    Tendsto (fun n : ℕ => a / 4^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- The bounded error in the parallelogram law disappears under doubling.
    Convergence at one point therefore determines the limit at every
    integer multiple, without assuming convergence elsewhere. -/
theorem four_quadratic {G : Type} [AddCommGroup G] (h : G → ℝ)
    (hc : ∃ C, ∀ P Q : G, |h (P+Q)+h (P-Q)-2*(h P+h Q)| ≤ C)
    (P : G) (d : ℤ) (L : ℝ)
    (ht : Tendsto (fun n : ℕ => h ((2^n : ℕ) • P) / 4^n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => h ((2^n : ℕ) • (d • P)) / 4^n) atTop (𝓝 ((d:ℝ)^2 * L)) := by
  obtain ⟨C,hC⟩ := hc
  let F (i : ℤ) (n : ℕ) := h ((2^n : ℕ) • (i • P)) / 4^n
  let T (i : ℤ) := Tendsto (F i) atTop (𝓝 ((i:ℝ)^2 * L))
  have ht₁ : Tendsto (F 1) atTop (𝓝 L) := by simpa [F] using ht
  have step (i : ℤ) (hi : T i) : T (i-1) ↔ T (i+1) := by
    let E (n : ℕ) := F (i+1) n + F (i-1) n - 2*(F i n + F 1 n)
    have he (n : ℕ) : -C / 4^n ≤ E n ∧ E n ≤ C / 4^n := by
      let X := (2^n : ℕ) • (i • P)
      let Y := (2^n : ℕ) • P
      have heq : E n = (h (X+Y) + h (X-Y) - 2*(h X + h Y)) / 4^n := by
        simp only [E,F,X,Y,add_smul,sub_smul,one_smul,smul_add,smul_sub]
        ring
      rw [heq]
      obtain ⟨hl,hr⟩ := abs_le.mp (hC X Y)
      exact ⟨div_le_div_of_nonneg_right hl (by positivity),
        div_le_div_of_nonneg_right hr (by positivity)⟩
    have hz : Tendsto E atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (scaled_zero (-C)) (scaled_zero C)
        (fun n => (he n).1) (fun n => (he n).2)
    unfold T at hi ⊢
    have hs := hz.add ((hi.add ht₁).const_mul 2)
    constructor
    · intro hprev
      rw [show ((↑(i+1) : ℝ)^2 * L) =
        0 + 2*((i:ℝ)^2 * L + L) - (↑(i-1) : ℝ)^2 * L by push_cast; ring]
      apply (hs.sub hprev).congr'
      filter_upwards with n
      unfold E
      ring
    · intro hnext
      rw [show ((↑(i-1) : ℝ)^2 * L) =
        0 + 2*((i:ℝ)^2 * L + L) - (↑(i+1) : ℝ)^2 * L by push_cast; ring]
      apply (hs.sub hnext).congr'
      filter_upwards with n
      unfold E
      ring
  suffices T d ∧ T (d+1) from this.1
  induction d using Int.induction_on with
  | zero =>
    exact ⟨by simpa [T,F] using scaled_zero (h 0), by simpa [T] using ht₁⟩
  | succ i ih => exact ⟨ih.2,(step _ ih.2).mp (by simpa using ih.1)⟩
  | pred i ih => exact ⟨(step _ ih.1).mpr ih.2,by simpa using ih.1⟩

#print axioms four_quadratic
end Buchi.S2
