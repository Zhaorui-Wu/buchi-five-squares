import IntegralEvaluation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Axis exchange on the noncontact domains of (6.6). -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Strips

def noncontact (F : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in 0..(C : ℝ)/U, ∫ y in 0..(C : ℝ)/U-x, F x y) -
  5 * (∫ x in 0..(L : ℝ)/U, ∫ y in 0..(C : ℝ)/U-x, F x y) +
  10 * (∫ x in 0..(L : ℝ)/U, ∫ y in 0..(L : ℝ)/U, F x y) -
  3 * (∫ x in 0..(L : ℝ)/U, ∫ y in 0..(z : ℝ)/U, F x y)

private theorem box_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [Measure.prod_restrict]
  have h : IntegrableOn (Function.uncurry F) (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
    rw [Icc_prod_Icc]
    exact hF.integrableOn_Icc
  exact h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem swap_box {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∫ y in c..d, ∫ x in a..b, F x y) = ∫ x in a..b, ∫ y in c..d, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact (integral_integral_swap hF).symm

private def cut (c : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :=
  if x + y ≤ c then F x y else 0

private theorem cut_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a c : ℝ) : Integrable (Function.uncurry (cut c F))
      ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc 0 (c-a)))) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ c} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  exact (box_integrable hF a c 0 (c-a)).indicator hm

private theorem cut_y (F : ℝ → ℝ → ℝ) {a c x : ℝ} (hx : x ∈ Icc a c) :
    (∫ y in 0..c-a, cut c F x y) = ∫ y in 0..c-x, F x y := by
  have hc : c - x ∈ Icc 0 (c-a) := ⟨sub_nonneg.mpr hx.2, sub_le_sub_left hx.1 _⟩
  rw [← intervalIntegral.integral_indicator hc]
  apply intervalIntegral.integral_congr
  intro y _
  simp [cut, Set.indicator, le_sub_iff_add_le']

private theorem cut_x (F : ℝ → ℝ → ℝ) {a c y : ℝ} (hy : y ∈ Icc 0 (c-a)) :
    (∫ x in a..c, cut c F x y) = ∫ x in a..c-y, F x y := by
  have hc : c - y ∈ Icc a c := ⟨le_sub_comm.mp hy.2, sub_le_self _ hy.1⟩
  rw [← intervalIntegral.integral_indicator hc]
  apply intervalIntegral.integral_congr
  intro x _
  simp [cut, Set.indicator, le_sub_iff_add_le]

theorem swap_triangle {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a c : ℝ} (ha : a ≤ c) :
    (∫ y in 0..c-a, ∫ x in a..c-y, F x y) = ∫ x in a..c, ∫ y in 0..c-x, F x y := by
  have h0 := sub_nonneg.mpr ha
  refine Eq.trans ?_ ((swap_box ha h0 (cut_integrable hF a c)).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le h0]
    exact fun _ hy => (cut_x F hy).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun _ hx => cut_y F hx

theorem triangle_slice_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    IntervalIntegrable (fun x => ∫ y in 0..c-x, F x y) volume a b := by
  have h : IntegrableOn (fun x => ∫ y in 0..c-a, cut c F x y) (Ioc a c) volume := by
    simp_rw [intervalIntegral.integral_of_le (sub_nonneg.mpr (ha.trans hb))]
    exact (cut_integrable hF a c).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  exact (h.congr_fun (fun _ hx => cut_y F (Ioc_subset_Icc_self hx)) measurableSet_Ioc).mono_set
    (Ioc_subset_Ioc_right hb)

theorem triangle_diff {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {l c : ℝ} (hl : 0 ≤ l) (hc : l ≤ c) :
    (∫ x in 0..c, ∫ y in 0..c-x, F x y) - (∫ x in l..c, ∫ y in 0..c-x, F x y) =
    (∫ x in 0..l, ∫ y in 0..c-x, F x y) := by
  exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
    (triangle_slice_integrable hF hl hc) (triangle_slice_integrable hF hc le_rfl)).symm

private theorem along_diag {f v : ℕ} (hf : 0 < f) (hv : v + f = C) (t : ℝ) :
    along 0 f C v t / U = (C : ℝ) / U - t := by
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  have hv' : (v : ℝ) - C = -(f : ℝ) := by
    have : (v : ℝ) + f = C := by exact_mod_cast hv
    linarith
  unfold along
  rw [hv']
  simp only [Nat.cast_zero, sub_zero]
  field_simp [U_pos.ne']
  ring

private theorem along_const (f v : ℕ) (t : ℝ) : along 0 f v v t = v := by simp [along]

private theorem kernel_swapped (i j : ℕ) (x y : ℝ) : kernel i j y x = kernel j i x y := by
  simp [kernel, add_comm]

theorem kernel_cont (i j : ℕ) : Continuous (Function.uncurry (kernel i j)) := by
  unfold Function.uncurry kernel
  fun_prop

/-- With swapped axes no change of integration order is needed. -/
theorem base_swap (j : ℕ) : baseIntegral j 0 true = noncontact (kernel 0 j) := by
  simp only [baseIntegral, noncontact, stripIntegral, ↓reduceIte, Nat.cast_zero, zero_div,
    along_diag (f := C) (v := 0) (by decide) (by decide),
    along_diag (f := L) (v := C-L) (by decide) (by decide),
    along_const, kernel_swapped j 0]

/-- In the direct orientation the D₁ term removes the x ≥ L triangle from D₀. -/
theorem base_normal (i j : ℕ) : baseIntegral i j false = noncontact (kernel i j) := by
  have hF := kernel_cont i j
  have hL : (0 : ℝ) ≤ (L : ℝ)/U := by positivity
  have hz : (0 : ℝ) ≤ (z : ℝ)/U := by positivity
  have hLC : (L : ℝ)/U ≤ (C : ℝ)/U :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show L ≤ C by decide)) U_pos.le
  have hC := hL.trans hLC
  have htri := swap_triangle hF hC
  rw [sub_zero] at htri
  have hsmall : ((C-L : ℕ) : ℝ)/U = (C : ℝ)/U - (L : ℝ)/U := by
    rw [Nat.cast_sub (show L ≤ C by decide), sub_div]
  simp only [baseIntegral, noncontact, stripIntegral, Bool.false_eq_true, ↓reduceIte,
    Nat.cast_zero, zero_div, along_diag (f := C) (v := 0) (by decide) (by decide),
    along_diag (f := C-L) (v := L) (by decide) (by decide), along_const,
    hsmall]
  rw [htri, swap_triangle hF hLC, triangle_diff hF hL hLC,
    swap_box hL hL (box_integrable hF _ _ _ _), swap_box hL hz (box_integrable hF _ _ _ _)]

#print axioms base_swap
#print axioms base_normal

private theorem iterated_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (F : ι → ℝ → ℝ → ℝ) (hF : ∀ i, Continuous (Function.uncurry (F i)))
    (b : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in 0..b, ∫ y in 0..g x, ∑ i ∈ s, a i * F i x y) =
    ∑ i ∈ s, a i * ∫ x in 0..b, ∫ y in 0..g x, F i x y := by
  have inner (x : ℝ) : (∫ y in 0..g x, ∑ i ∈ s, a i * F i x y) =
      ∑ i ∈ s, a i * ∫ y in 0..g x, F i x y := by
    rw [intervalIntegral.integral_finsetSum (f := fun i y => a i * F i x y)
      (fun i _ => (continuous_const.mul ((hF i).uncurry_left x)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul]
  have outer (i : ι) : Continuous (fun x => ∫ y in 0..g x, F i x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hF i) hg
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum (f := fun i x => a i * ∫ y in 0..g x, F i x y)
    (fun i _ => (continuous_const.mul (outer i)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]

theorem noncontact_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (F : ι → ℝ → ℝ → ℝ)
    (hF : ∀ i, Continuous (Function.uncurry (F i))) :
    noncontact (fun x y => ∑ i ∈ s, a i * F i x y) = ∑ i ∈ s, a i * noncontact (F i) := by
  have ht := iterated_sum s a F hF
  unfold noncontact
  rw [ht _ (fun x => (C : ℝ)/U - x) (continuous_const.sub continuous_id'),
      ht _ (fun x => (C : ℝ)/U - x) (continuous_const.sub continuous_id'),
      ht _ (fun _ => (L : ℝ)/U) continuous_const, ht _ (fun _ => (z : ℝ)/U) continuous_const]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms noncontact_sum

end Buchi.S6.Strips
