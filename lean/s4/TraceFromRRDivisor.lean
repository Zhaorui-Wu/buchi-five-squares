import TraceFromRRLocal

open NumberField MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K : Type} [Field K] [NumberField K] {u w : Place K → ℝ} {U W : ℝ}

/-- Normalized mass of an effective local majorant, tested on every
finite packet of places. This does not require a bound on the support. -/
structure Effective (u : Place K → ℝ) (U : ℝ) : Prop where
  one : ∀ p, 1 ≤ u p
  mass : ∀ s, ∑ p ∈ packet s, weight p * Real.log (u p) ≤ U

theorem Effective.mul (hu : Effective u U) (hw : Effective w W) :
    Effective (fun p => u p * w p) (U+W) where
  one p := one_le_mul_of_one_le_of_one_le (hu.one p) (hw.one p)
  mass s := by
    have he (p) := Real.log_mul (zero_lt_one.trans_le (hu.one p)).ne'
      (zero_lt_one.trans_le (hw.one p)).ne'
    simp only [he,mul_add,Finset.sum_add_distrib]
    exact add_le_add (hu.mass s) (hw.mass s)

theorem Effective.pow (hu : Effective u U) (n : ℕ) :
    Effective (fun p => u p ^ n) (n*U) where
  one p := one_le_pow₀ (hu.one p)
  mass s := by
    simp only [Real.log_pow,mul_left_comm (weight _) (n:ℝ),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu.mass s) (by positivity)

theorem Effective.height (hu : Effective u U) (z : K) (hz : ∀ p, v p z ≤ u p) :
    absoluteLogHeight z ≤ U := by
  obtain ⟨s,hs,_,_⟩ := cover (fun _ : Unit => z) z 0
  rw [← NF.height z hs]
  exact (Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (hu.one p) (hz p))) (weight_nonneg p))).trans (hu.mass s)

theorem effectiveConv (k : ℕ) :
    Effective (fun p : Place K => conv p k) ((k:ℝ)+1) where
  one p := conv_one p k
  mass s := by
    have he (p : Place K) : Real.log (conv p k) =
        (if arch p then (1:ℝ) else 0) * Real.log ((k:ℝ)+1) := by
      unfold conv
      split <;> simp
    simp only [he,← mul_assoc,← Finset.sum_mul,normalized,one_mul]
    exact Real.log_le_self (by positivity)

theorem effectiveScalar (x : K) (hx : absoluteLogHeight x ≤ U) :
    Effective (fun p => max 1 (v p x)) U where
  one p := le_max_left _ _
  mass s := by
    classical
    obtain ⟨t,ht,_,_⟩ := cover (fun _ : Unit => x) x 0
    have hs : packet s ⊆ packet (s ∪ t) := by
      rintro (p|p) hp <;> simp [packet] at hp ⊢
      exact Or.inl hp
    have hm : support x ⊆ ((s ∪ t : Finset (FinitePlace K)) : Set (FinitePlace K)) :=
      fun p hp => Finset.mem_union_right _ (ht hp)
    rw [← NF.height x hm] at hx
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
      mul_nonneg (weight_nonneg p) (Real.log_nonneg (le_max_left _ _))).trans hx

#print axioms Effective.height
#print axioms effectiveScalar
end Buchi.S4.Window.NF.RR
