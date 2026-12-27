import ParamScale

open Matrix Height Buchi.S4 Buchi.S4.Window
open MordellPlaneCurves.Arithmetic.PlaneModel
noncomputable section
namespace Buchi.S3.Param
local notation "KA" => AlgebraicNumbers

variable {l : ℝ} {n : ℕ}

def smallEntry (l : ℝ) (x : KA) : Prop :=
  ∃ z : ℤ, (z:KA) = x ∧ |(z:ℝ)| ≤ Real.exp ((B:ℝ)^39*l)

private theorem detBudget (hl : 1 ≤ l) (hn : n ≤ B)
    {m : ℕ} (hm : m ≤ (n+1)^2) :
    Real.log (Nat.factorial m) + (m:ℝ)*((B:ℝ)^39*l) ≤ (B:ℝ)^42*l := by
  have hb : (m:ℝ)^2 + (m:ℝ)*(B:ℝ)^39 ≤ (B:ℝ)^42 := by
    have h : m ≤ (B+1)^2 := hm.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
    exact_mod_cast (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_right (B^39) h)).trans
      (by decide : ((B+1)^2)^2 + (B+1)^2*B^39 ≤ B^42)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [add_mul]
  exact add_le_add ((logFactorial' m).trans (le_mul_of_one_le_right (by positivity) hl)) le_rfl
where
  logFactorial' (m : ℕ) : Real.log (Nat.factorial m) ≤ (m:ℝ)^2 := by
    have hf : 0 < (Nat.factorial m:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h : Real.log (m:ℝ) ≤ m := by
      by_cases hm : m = 0
      · simp [hm]
      · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have ht := Real.log_le_log hf (show (Nat.factorial m:ℝ) ≤ (m:ℝ)^m by
      exact_mod_cast m.factorial_le_pow)
    rw [Real.log_pow] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (pow_two _).symm)

private theorem smallDet (hl : 1 ≤ l) (hn : n ≤ B)
    (A : Matrix (SampleIndex n) (SampleIndex n) KA) (hA : ∀ i j, smallEntry l (A i j)) :
    ∃ z : ℤ, (z:KA) = A.det ∧ logHeight₁ (z:ℚ) ≤ (B:ℝ)^42*l := by
  unfold smallEntry at hA
  choose t ht hb using hA
  let D : Matrix (SampleIndex n) (SampleIndex n) ℤ := Matrix.of t
  refine ⟨D.det, ?_, ?_⟩
  · rw [Int.cast_det, show (D.map fun z => (z:KA)) = A by ext i j; exact ht i j]
  let m := Fintype.card (SampleIndex n)
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := D.map fun z => (z:ℝ)) (x := Real.exp ((B:ℝ)^39*l)) hb
  rw [← Int.cast_det, nsmul_eq_mul] at h
  have he : logHeight₁ (D.det:ℚ) = Real.log (max |(D.det:ℝ)| 1) := by
    rw [Rat.logHeight₁_eq_log_max]
    simp
  rw [he]
  have hf : 1 ≤ (Nat.factorial m:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h1 := one_le_mul_of_one_le_of_one_le hf
    (one_le_pow₀ (Real.one_le_exp (by positivity : 0 ≤ (B:ℝ)^39*l)) (n := m))
  refine (Real.log_le_log (by positivity) (max_le h h1)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  exact detBudget hl hn (sampleColumns n)

theorem kernelRatio {ι : Type} [Fintype ι] (hl : 1 ≤ l) (hn : n ≤ B)
    (A : Matrix ι (SampleIndex n) KA) (hA : ∀ i j, smallEntry l (A i j))
    (g : SampleIndex n → ℚ)
    (hk : ∀ c, A.mulVec c = 0 ↔ ∃ b : KA, c = b • (fun i => algebraMap ℚ KA (g i)))
    (k : SampleIndex n) (hg : g k ≠ 0) (i : SampleIndex n) :
    logHeight₁ (g i / g k) ≤ (B:ℝ)^43*l := by
  obtain ⟨r,_,hq⟩ := kernelMinors A _ hk k ((map_ne_zero _).mpr hg)
  let D := (augmented A k).submatrix r id
  have h0 : smallEntry l 0 := ⟨0, by simp, by simp [Real.exp_nonneg]⟩
  have h1 : smallEntry l 1 := ⟨1, by simp, by simpa using
    (Real.one_le_exp (by positivity : 0 ≤ (B:ℝ)^39*l))⟩
  have h (i j) : smallEntry l (D i j) := by
    change smallEntry l ((r i).elim (Pi.single k 1) A j)
    cases r i with
    | none =>
      change smallEntry l ((Pi.single k (1:KA) : SampleIndex n → KA) j)
      rw [Pi.single_apply]
      split <;> assumption
    | some t => exact hA t j
  have h' (s t) : smallEntry l (D.updateCol i (rhs r) s t) := by
    by_cases he : t = i
    · subst t
      rw [updateCol_self, rhs]
      cases r s
      · exact h1
      · exact h0
    · rw [updateCol_ne he]
      exact h s t
  obtain ⟨u,hu,hU⟩ := smallDet hl hn D h
  obtain ⟨v,hv,hV⟩ := smallDet hl hn _ h'
  have he : g i / g k = (v:ℚ) / u := by
    apply (algebraMap ℚ KA).injective
    rw [map_div₀, map_div₀, map_intCast, map_intCast, hu, hv]
    exact hq i
  rw [he, div_eq_mul_inv]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  refine (add_le_add hV hU).trans ?_
  rw [← two_mul, pow_succ (B:ℝ) 42, mul_comm _ (B:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 2 ≤ B by decide)) (by positivity)

#print axioms kernelRatio
end Buchi.S3.Param
