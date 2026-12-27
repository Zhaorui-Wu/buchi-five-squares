import PlaceNumberField
import SamplingLocal

open NumberField Matrix MordellPlaneCurves.AbcStatement
noncomputable section
namespace Buchi.S4.Window.NF.RR
variable {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

/-- Each matrix entry is charged once. The factorial is present at the
infinite places only, even if the rows were obtained in a large extension. -/
private theorem detLocal (D : Matrix I I K) (p : Place K) :
    Real.log (max 1 (v p D.det)) ≤
      (if arch p then (1:ℝ) else 0) * Real.log (Nat.factorial (Fintype.card I) : ℝ) +
      ∑ i, ∑ j, Real.log (max 1 (v p (D i j))) := by
  let h (i : I) := ∏ j, max 1 (v p (D i j))
  have hh (i) : 1 ≤ h i := Finset.one_le_prod₀ (fun _ _ => le_max_left _ _)
  have hl (i j) : v p (D i j) ≤ h i := by
    simpa only [h,max_comm] using
      Finset.le_prod_max_one (Finset.mem_univ j) (fun j => v p (D i j))
  have hb := minorBounds (v p) D 0 h hl
    (fun i => by simp only [Pi.zero_apply,map_zero]; exact zero_le_one.trans (hh i)) D (.inl rfl)
  let f : ℝ := Nat.factorial (Fintype.card I)
  let c := if arch p then f else 1
  have hf : 1 ≤ f := by
    unfold f
    exact_mod_cast (show 1 ≤ (Fintype.card I).factorial from Nat.factorial_pos _)
  have hc : 1 ≤ c := by unfold c; split <;> first | exact hf | exact le_rfl
  have hm : v p D.det ≤ c * ∏ i, h i := by
    unfold c
    split
    · exact hb.1
    · rename_i he
      rw [one_mul]
      exact hb.2 (ultra p (Bool.eq_false_iff.mpr he))
  have ht : Real.log c = (if arch p then (1:ℝ) else 0) * Real.log f := by
    unfold c
    split <;> simp
  have hx (i) : Real.log (h i) = ∑ j, Real.log (max 1 (v p (D i j))) :=
    Real.log_prod (fun j _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  apply (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (one_le_mul_of_one_le_of_one_le hc (Finset.one_le_prod₀ (fun i _ => hh i))) hm)).trans
  rw [Real.log_mul (zero_lt_one.trans_le hc).ne'
    (Finset.prod_pos (fun i _ => zero_lt_one.trans_le (hh i))).ne',
    Real.log_prod (fun i _ => (zero_lt_one.trans_le (hh i)).ne'),ht]
  simp only [hx,f,le_refl]

theorem detHeight (D : Matrix I I K) {H : ℝ}
    (hD : ∀ i j, absoluteLogHeight (D i j) ≤ H) :
    absoluteLogHeight D.det ≤ (Fintype.card I : ℝ)^2 * (1 + H) := by
  obtain ⟨s,hd,_,hs⟩ := cover (fun ij : I × I => D ij.1 ij.2) D.det 0
  let m := Fintype.card I
  let c := Real.log (Nat.factorial m : ℝ)
  have hc : c ≤ (m:ℝ)^2 := by
    have hh : (Nat.factorial m : ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
    apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_pow,sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
  have he (i j : I) : ∑ p ∈ packet s, weight p * Real.log (max 1 (v p (D i j))) ≤ H :=
    (height (D i j) (hs (i,j))).trans_le (hD i j)
  rw [← height D.det hd]
  apply (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (detLocal D p) (weight_nonneg p)).trans
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, normalized, one_mul]
  rw [mul_one]
  apply add_le_add hc
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, H := Finset.sum_le_sum fun i _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => he i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

#print axioms detHeight
end Buchi.S4.Window.NF.RR
