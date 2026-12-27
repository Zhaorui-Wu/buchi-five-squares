import MeanDefs

/-! §6: the four noncontact integrals of a single quadrant and a finite sum
of quadrants.  The closed thresholds are retained throughout. -/

noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Mean

private theorem upper_integral (f : ℝ → ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (∫ x in 0..t, if a ≤ x then f x else 0) = ∫ x in a..max a t, f x := by
  change (∫ x in 0..t, (Ici a).indicator f x) = _
  have hc : Icc 0 t ∩ Ici a = Icc a t := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans h.1, h.2⟩, h.1⟩⟩
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, hc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (le_max_left _ _)]
  rcases le_total a t with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Ioc_eq_empty (not_lt.mpr h), Ioc_eq_empty (lt_irrefl a)]

private theorem upper_length {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ x in 0..t, if a ≤ x then (1:ℝ) else 0) = max (t - a) 0 := by
  rcases le_total 0 t with ht | ht
  · rw [upper_integral (fun _ => 1) ha ht, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, ← max_sub_sub_right, sub_self, max_comm]
  · rw [intervalIntegral.integral_of_ge ht, max_eq_right (sub_nonpos.mpr (ht.trans ha)),
      integral_Ioc_eq_integral_Ioo]
    have hz : EqOn (fun x => if a ≤ x then (1:ℝ) else 0) (fun _ => 0) (Ioo t 0) := by
      intro x hx
      exact ite_eq_right (not_le.mpr (hx.2.trans_le ha))
    rw [setIntegral_congr_fun measurableSet_Ioo hz]
    simp

theorem step_inner_integrable (a b x t : ℝ) :
    IntervalIntegrable (step a b x) volume 0 t := by
  by_cases ha : a ≤ x
  · have h : step a b x = (Ici b).indicator (fun _ => (1:ℝ)) := by
      funext y
      simp [step, ha, Set.indicator]
    rw [h, intervalIntegrable_iff]
    exact (intervalIntegrable_const (c := (1:ℝ))).def'.integrable.indicator measurableSet_Ici
  · simp [show step a b x = fun _ => 0 by funext y; simp [step, ha]]

theorem step_inner (a b x t : ℝ) (hb : 0 ≤ b) :
    (∫ y in 0..t, step a b x y) = if a ≤ x then max (t - b) 0 else 0 := by
  by_cases h : a ≤ x
  · simpa only [step, h, true_and, ↓reduceIte] using upper_length hb t
  · simp [step, h]

theorem step_outer_integrable {g : ℝ → ℝ} (a b t : ℝ) (hg : Continuous g) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => ∫ y in 0..g x, step a b x y) volume 0 t := by
  simp_rw [step_inner _ _ _ _ hb]
  have hc : Continuous (fun x => max (g x - b) 0) := (hg.sub continuous_const).max continuous_const
  rw [intervalIntegrable_iff]
  exact (hc.intervalIntegrable 0 t (μ := volume)).def'.integrable.indicator
    (measurableSet_Ici (a := a))

private theorem triangle_step {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (∫ x in 0..t, ∫ y in 0..54-x, step a b x y) = Lattice.D1 54 t a b := by
  simp_rw [step_inner _ _ _ _ hb]
  rw [upper_integral (fun x => max (54-x-b) 0) ha ht]
  have hd (x : ℝ) : HasDerivAt (fun s => max (54-s-b) 0 ^ 2)
      (-2 * max (54-x-b) 0) x := by
    have he := (Strips.hasDerivAt_posPow 1 (by decide) (54-x-b)).comp x
      (((hasDerivAt_id' x).const_sub (54:ℝ)).sub_const b)
    apply he.congr_deriv
    push_cast
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := max a t)
    (f := fun x => max (54-x-b) 0 ^ 2) (f' := fun x => -2 * max (54-x-b) 0)
    (fun x _ => hd x) ((show Continuous (fun x : ℝ => -2 * max (54-x-b) 0) by
      fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  unfold Lattice.D1 Lattice.D0 Lattice.triangle
  linarith only [he]

private theorem box_step {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (u : ℝ) :
    (∫ x in 0..t, ∫ y in 0..u, step a b x y) = max (t-a) 0 * max (u-b) 0 := by
  simp_rw [step_inner _ _ _ _ hb]
  rw [upper_integral (fun _ => max (u-b) 0) ha ht, intervalIntegral.integral_const,
    smul_eq_mul, ← max_sub_sub_right, sub_self, max_comm 0]

private theorem savings_step (a b : ℝ) (hb : 0 ≤ b) :
    10 * (max (10.83-a) 0 * max (10.83-b) 0) -
      3 * (max (10.83-a) 0 * max (0.05-b) 0) = Lattice.S 54 10.83 a b := by
  have he : (∑ i : Fin 5, Lattice.savingRate 54 10.83 b i.val) =
      10 * max (10.83-b) 0 - 3 * max (0.05-b) 0 := by
    by_cases h : 10.83 ≤ b
    · simp [Lattice.savingRate, max_eq_right (by linarith : 10.83-b ≤ 0),
        max_eq_right (by linarith : 0.05-b ≤ 0)]
    have h₁ : 0 ≤ 10.83-b := by linarith
    have h₂ : 0 ≤ 54-10.83-b := by linarith
    have h₄ : min (4 * (10.83-b)) (54-10.83-b) =
        4 * (10.83-b) - 3 * max (0.05-b) 0 := by
      rcases le_total 0.05 b with e | e
      · rw [max_eq_right (sub_nonpos.mpr e), min_eq_left (by linarith)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr e), min_eq_right (by linarith)]
        ring
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Lattice.savingRate, max_eq_left h₁,
      max_eq_left h₂, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have u : 10.83-b ≤ 54-10.83-b := by linarith
    have v : 2*(10.83-b) ≤ 54-10.83-b := by linarith
    have w : 3*(10.83-b) ≤ 54-10.83-b := by linarith
    norm_num only [zero_mul, one_mul] at h₂ h₄ u v w ⊢
    rw [min_eq_left h₂, min_eq_left u, min_eq_left v, min_eq_left w, h₄]
    ring
  rw [Lattice.S, he]
  ring

theorem plain_step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Strips.noncontact (step a b) =
      Lattice.D0 54 a b - 5 * Lattice.D1 54 10.83 a b + Lattice.S 54 10.83 a b := by
  have hC : (Strips.C : ℝ)/Strips.U = 54 := by norm_num [Strips.C, Strips.U]
  have hL : (Strips.L : ℝ)/Strips.U = 10.83 := by norm_num [Strips.L, Strips.U]
  have hz : (Strips.z : ℝ)/Strips.U = 0.05 := by
    norm_num [Strips.z, Strips.C, Strips.L, Strips.U]
  have h0 : Lattice.D1 54 54 a b = Lattice.D0 54 a b := by
    have h : 54 - max a 54 - b ≤ 0 := by linarith [le_max_right a 54]
    simp [Lattice.D1, Lattice.D0, Lattice.triangle, max_eq_right h]
  rw [Strips.noncontact, hC, hL, hz, triangle_step ha hb (by norm_num : (0:ℝ) ≤ 54),
    triangle_step ha hb (by norm_num : (0:ℝ) ≤ 10.83), h0,
    box_step ha hb (by norm_num : (0:ℝ) ≤ 10.83), box_step ha hb (by norm_num : (0:ℝ) ≤ 10.83),
    ← savings_step a b hb]
  ring

variable {ι : Type*} (s : Finset ι) (a b : ι → ℝ)

theorem emp_inner_integrable (x t : ℝ) :
    IntervalIntegrable (emp s a b x) volume 0 t := by
  change IntervalIntegrable (fun y => ∑ i ∈ s, step (a i) (b i) x y) volume 0 t
  simpa only [Finset.sum_fn] using
    IntervalIntegrable.sum s (f := fun i y => step (a i) (b i) x y)
      (fun _ _ => step_inner_integrable _ _ _ _)

theorem emp_inner (x t : ℝ) :
    (∫ y in 0..t, emp s a b x y) = ∑ i ∈ s, ∫ y in 0..t, step (a i) (b i) x y :=
  intervalIntegral.integral_finsetSum (s := s) (f := fun i y => step (a i) (b i) x y)
    (fun _ _ => step_inner_integrable _ _ _ _)

theorem emp_outer_integrable (hb : ∀ i ∈ s, 0 ≤ b i)
    (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    IntervalIntegrable (fun x => ∫ y in 0..g x, emp s a b x y) volume 0 t := by
  simp_rw [emp_inner]
  simpa only [Finset.sum_fn] using
    IntervalIntegrable.sum s (f := fun i x => ∫ y in 0..g x, step (a i) (b i) x y)
      (fun i hi => step_outer_integrable _ _ _ hg (hb i hi))

theorem emp_outer (hb : ∀ i ∈ s, 0 ≤ b i) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    (∫ x in 0..t, ∫ y in 0..g x, emp s a b x y) =
      ∑ i ∈ s, ∫ x in 0..t, ∫ y in 0..g x, step (a i) (b i) x y := by
  simp_rw [emp_inner]
  exact intervalIntegral.integral_finsetSum (s := s)
    (f := fun i x => ∫ y in 0..g x, step (a i) (b i) x y)
    (fun i hi => step_outer_integrable _ _ _ hg (hb i hi))

theorem noncontact_emp (hb : ∀ i ∈ s, 0 ≤ b i) :
    Strips.noncontact (emp s a b) = ∑ i ∈ s, Strips.noncontact (step (a i) (b i)) := by
  unfold Strips.noncontact
  have ht := emp_outer s a b hb
  rw [ht (fun x => (Strips.C : ℝ)/Strips.U - x) (continuous_const.sub continuous_id'),
      ht (fun x => (Strips.C : ℝ)/Strips.U - x) (continuous_const.sub continuous_id'),
      ht (fun _ => (Strips.L : ℝ)/Strips.U) continuous_const,
      ht (fun _ => (Strips.z : ℝ)/Strips.U) continuous_const]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

theorem plain_emp (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Strips.noncontact (emp s a b) = ∑ i ∈ s,
      (Lattice.D0 54 (a i) (b i) - 5 * Lattice.D1 54 10.83 (a i) (b i) +
        Lattice.S 54 10.83 (a i) (b i)) := by
  rw [noncontact_emp s a b hb]
  exact Finset.sum_congr rfl fun i hi => plain_step _ _ (ha i hi) (hb i hi)

#print axioms plain_emp
end Buchi.S6.Mean
