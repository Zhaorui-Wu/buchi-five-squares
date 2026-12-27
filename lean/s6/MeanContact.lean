import MeanContactSlice

/-! Integration of empirical contact terms. Each affine face contributes
only the difference of the clipped potentials at its two endpoints. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Mean
open Strips

private def FaceVal (a b : ℝ) (k : ℕ) (l u : ℝ) : Prop :=
  IntervalIntegrable (contactRow (side a b) k) volume l u ∧
  (∫ y in l..u, contactRow (side a b) k y) =
    potential a k (max b l) - potential a k (max b u)

variable {k d f p q : ℕ} {m : ℤ} {a b l u r : ℝ}

private theorem FaceVal.append (h : FaceVal a b k l r) (h' : FaceVal a b k r u) :
    FaceVal a b k l u := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h.1 h'.1, h.2, h'.2]
  ring

private theorem zero_face (a : ℝ) (k : ℕ) (hl : l ≤ u) (hu : u ≤ b) :
    FaceVal a b k l u := by
  have he : ∀ y ∈ Ioo l u, contactRow (side a b) k y = 0 :=
    fun _ hy => side_row_zero _ _ _ (hy.2.trans_le hu)
  constructor
  · apply (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo
    rw [uIoo_of_le hl]
    exact fun _ hy => (he _ hy).symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le hl (g := fun _ => 0) he,
      max_eq_left (hl.trans hu), max_eq_left hu, sub_self]
    simp

private theorem H_deriv (h : Face k d f p q m) {y : ℝ} (hy : y ∈ Ioo (V d) (V f)) :
    HasDerivAt (Hk k) (-(m:ℝ)/2) y := by
  have hg : HasDerivAt (fun t : ℝ => V C - (V p + (m : ℝ)*(t - V d) + V Strips.b)/2)
      (-(m:ℝ)/2) y := by
    simpa only [mul_one, neg_div] using
      (((((((hasDerivAt_id' y).sub_const (V d)).const_mul (m : ℝ)).const_add (V p)).add_const
        (V Strips.b)).div_const (2 : ℝ)).const_sub (V C))
  apply hg.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht
  have he := h.affine t ht
  rw [rightEdge] at he
  linarith

private theorem H_cont (k : ℕ) : Continuous (Hk k) := by
  unfold Hk Lattice.H Lattice.Astar
  fun_prop

private theorem active_face (a : ℝ) (h : Face k d f p q m)
    (hl : V d ≤ l) (hu : l ≤ V f) (hb : b ≤ l) : FaceVal a b k l (V f) := by
  have hm : Ioo l (V f) ⊆ Ioo (V d) (V f) := Ioo_subset_Ioo_left hl
  have hy0 {y : ℝ} (hy : y ∈ Ioo l (V f)) : 0 ≤ y :=
    (show 0 ≤ V d by unfold V; positivity).trans (hm hy).1.le
  have hi : IntervalIntegrable (contactRow (side a b) k) volume l (V f) := by
    have hc : Continuous (fun y => (-(m:ℝ)/2) * width a (Hk k y)) := by
      have := H_cont k
      unfold width
      fun_prop
    apply (hc.intervalIntegrable _ _).congr_uIoo
    rw [uIoo_of_le hu]
    intro y hy
    rw [side_row a b k (hb.trans hy.1.le) (hy0 hy), h.derivative (hm hy)]
  refine ⟨hi, ?_⟩
  rw [max_eq_right hb, max_eq_right (hb.trans hu),
    show potential a k l - potential a k (V f) =
      -potential a k (V f) - -potential a k l by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => -potential a k y)
    hu _ _ hi
  · have := H_cont k
    unfold potential Lattice.D2 Lattice.D0 Lattice.triangle
    exact (show Continuous _ by fun_prop).continuousOn
  · intro y hy
    have hd := H_deriv h (hm hy)
    have hd0 (x : ℝ) := (triangle_deriv _).comp y (hd.const_sub (V C - x))
    rw [side_row a b k (hb.trans hy.1.le) (hy0 hy), hd.deriv]
    convert ((hd0 (V L)).sub (hd0 (clipped a))).neg using 1
    · rfl
    · unfold width
      ring

private theorem whole_face (a b : ℝ) (h : Face k d f p q m) : FaceVal a b k (V d) (V f) := by
  have hf := (V_mono h.good.1).le
  rcases le_total b (V d) with hb | hb
  · exact active_face a h le_rfl hf hb
  rcases le_total b (V f) with hb' | hb'
  · exact (zero_face a k hb le_rfl).append (active_face a h hb hb' le_rfl)
  · exact zero_face a k hf hb'

private theorem potential_zero (a : ℝ) {y : ℝ} (hy : V C - Hk k y ≤ V L) :
    potential a k y = 0 := by
  have hh : V C - max (V L) (min (V C) ((a + V Strips.b)/2)) - Hk k y ≤ 0 :=
    by linarith [le_max_left (V L) (min (V C) ((a + V Strips.b)/2))]
  simp only [potential, Lattice.D2, Lattice.D0, Lattice.triangle,
    max_eq_right hh, max_eq_right (by linarith : V C - V L - Hk k y ≤ 0), sub_self]

private theorem actual_contact (a b : ℝ) (hk : k < 5) :
    IntervalIntegrable (contactRow (side a b) k) volume 0 (V C - V L) ∧
    (∫ y in 0..V C - V L, contactRow (side a b) k y) = potential a k b := by
  have hv := (whole_face a b (face_left hk)).append
    ((whole_face a b (face_middle hk)).append (whole_face a b (face_right k)))
  have hi := empty_integrable (side a b) hk
  have hc : (∫ y in (0 : ℝ)..V (w k), contactRow (side a b) k y) = 0 := by
    have h : 0 ≤ V (w k) := by unfold V; positivity
    exact (intervalIntegral.integral_congr_Ioo_of_le h
      (g := fun _ => (0 : ℝ)) (fun _ hy => emptyRow _ hk hy.2.le)).trans (by simp)
  rw [← end_eq]
  refine ⟨hi.trans hv.1, ?_⟩
  have he : potential a k (max b (V (C-L))) = 0 := by
    apply potential_zero
    let z := max b (V (C-L))
    have h1 : z ≤ Hk k z := by
      unfold Hk Lattice.H Lattice.Astar
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    have h2 : V C - V L ≤ z := by rw [← end_eq]; exact le_max_right _ _
    exact sub_le_comm.mp (h2.trans h1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hv.1, hc, zero_add,
    hv.2, he, sub_zero]
  rcases le_total b (V (w k)) with h | h
  · rw [max_eq_right h, potential_zero a (no_contact hk le_rfl), potential_zero a (no_contact hk h)]
  · rw [max_eq_left h]

theorem side_row_integrable (a b : ℝ) {k : ℕ} (hk : k < 5) :
    IntervalIntegrable (contactRow (side a b) k) volume 0 (V C - V L) :=
  (actual_contact a b hk).1

theorem contact_step (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    contactDomain (side a b) = ∑ i : Fin 5, Lattice.D2 54 10.83 (0.801880 * 27) a
      (Lattice.H 10.83 (0.801880 * 27) b i.val) := by
  unfold contactDomain
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [(actual_contact a b i.isLt).2, potential, Hk, paper_constants.1,
    paper_constants.2.1, paper_constants.2.2]

section
variable {ι : Type*} (s : Finset ι) (a b : ι → ℝ)

theorem empSide_integrable (y l u : ℝ) :
    IntervalIntegrable (fun t => empSide s a b (2*t - V Strips.b) y) volume l u := by
  convert IntervalIntegrable.sum s (fun i _ => side_integrable (a i) (b i) y l u) using 1
  funext t
  rw [Finset.sum_apply]
  rfl

theorem empSide_row (k : ℕ) :
    contactRow (empSide s a b) k = fun y => ∑ i ∈ s, contactRow (side (a i) (b i)) k y := by
  funext y
  unfold contactRow empSide
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => side (a i) (b i) (2*t - V Strips.b) y)
    (fun i _ => side_integrable _ _ _ _ _), Finset.mul_sum]

theorem empSide_row_integrable {k : ℕ} (hk : k < 5) :
    IntervalIntegrable (contactRow (empSide s a b) k) volume 0 (V C - V L) := by
  rw [empSide_row]
  convert IntervalIntegrable.sum s (fun i _ => side_row_integrable (a i) (b i) hk) using 1
  funext y
  rw [Finset.sum_apply]

theorem contact_empSide :
    contactDomain (empSide s a b) = ∑ i ∈ s, contactDomain (side (a i) (b i)) := by
  unfold contactDomain
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [empSide_row]
  exact intervalIntegral.integral_finsetSum (f := fun i => contactRow (side (a i) (b i)) k)
    (fun i _ => side_row_integrable _ _ (Finset.mem_range.mp hk))

end
#print axioms contact_step
#print axioms contact_empSide
end Buchi.S6.Mean
