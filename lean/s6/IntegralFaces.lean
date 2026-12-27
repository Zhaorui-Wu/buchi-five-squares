import IntegralEvaluation
import LatticeRank

/-! §6: exact contact faces for the piecewise function H from the lattice count. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Strips

def V (a : ℕ) : ℝ := (a : ℝ) / U
def Hk (k : ℕ) (y : ℝ) : ℝ := Lattice.H (V L) (V b) y k
def rightEdge (k : ℕ) (y : ℝ) : ℝ := 2 * (V C - Hk k y) - V b

theorem V_mono : StrictMono V := by
  intro r s h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) U_pos

theorem e_eq : V e = 2 * V L - V b := by norm_num [V, e, L, b, U]
theorem end_eq : V (C-L) = V C - V L := by norm_num [V, C, L, U]
theorem mid_eq : V mid = 2 * V C - 3 * V b := by norm_num [V, mid, C, b, U]

theorem w_eq {k : ℕ} (hk : k < 5) :
    (6-(k : ℝ))*V (w k) = 10 * V L - 2 * V C - k * V e := by
  interval_cases k <;> norm_num [V, w, e, C, b, L, U]

theorem top_eq {k : ℕ} (hk : k < 5) :
    V (top k) = 2 * (V C - V L) - k * (V b - V L) - V b := by
  interval_cases k <;> norm_num [V, top, C, b, L, U]

theorem e_lt_w {k : ℕ} (hk : k < 5) : V e < V (w k) := by
  apply V_mono
  interval_cases k <;> decide +kernel

theorem Hk_first {k : ℕ} {y : ℝ} (hy : y ≤ V e) : Hk k y = 4*V L - 3*y := by
  have hl := hy.trans (V_mono (show e < L by decide)).le
  rw [Hk, Lattice.H, Lattice.Astar, max_eq_left (sub_nonneg.mpr hl), max_eq_right hl,
    max_eq_right (show (y + V b) / 2 - V L ≤ 0 by linarith [e_eq])]
  ring

theorem edge_left {k : ℕ} {y : ℝ} (hk : k < 5) (he : V e ≤ y) (hl : y ≤ V L) :
    rightEdge k y = V e + (6-(k : ℝ)) * (y - V (w k)) := by
  rw [rightEdge, Hk, Lattice.H, Lattice.Astar, max_eq_left (sub_nonneg.mpr hl),
    max_eq_right hl, max_eq_left (show 0 ≤ (y + V b) / 2 - V L by linarith [e_eq])]
  have hw := w_eq hk
  rw [e_eq] at hw ⊢
  linarith

theorem edge_middle {k : ℕ} {y : ℝ} (hk : k < 5) (hl : V L ≤ y) (hb : y ≤ V b) :
    rightEdge k y = V (top k) + ((k : ℝ)-2) * (y - V L) := by
  rw [rightEdge, Hk, Lattice.H, Lattice.Astar, max_eq_right (sub_nonpos.mpr hl),
    max_eq_left hl, max_eq_left (show 0 ≤ (y + V b) / 2 - y by linarith), top_eq hk]
  ring

theorem edge_right {k : ℕ} {y : ℝ} (hb : V b ≤ y) :
    rightEdge k y = V mid + (-2) * (y - V b) := by
  have hl := (V_mono (show L < b by decide)).le.trans hb
  rw [rightEdge, Hk, Lattice.H, Lattice.Astar, max_eq_right (sub_nonpos.mpr hl),
    max_eq_left hl, max_eq_right (show (y + V b) / 2 - y ≤ 0 by linarith), mid_eq]
  ring

theorem no_contact {k : ℕ} {y : ℝ} (hk : k < 5) (hy : y ≤ V (w k)) :
    V C - Hk k y ≤ V L := by
  rcases le_total y (V e) with h | h
  · rw [Hk_first h]
    have h' : V C - (4*V L - 3*V e) ≤ V L := by norm_num [V, C, L, e, b, U]
    linarith
  have hw := (contact_geometry ⟨k, hk⟩).1.1
  have he := edge_left hk h (hy.trans (V_mono hw).le)
  have hk' : (k : ℝ) < 5 := by exact_mod_cast hk
  have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 6-(k : ℝ)) (sub_nonpos.mpr hy)
  unfold rightEdge at he
  linarith [e_eq]

structure Face (k d f u v : ℕ) (m : ℤ) : Prop where
  good : Good d f e u v m
  affine : ∀ y ∈ Icc (V d) (V f), rightEdge k y = V u + (m : ℝ)*(y - V d)

theorem face_left {k : ℕ} (hk : k < 5) : Face k (w k) L e (top k) (6-(k : ℤ)) := by
  refine ⟨(contact_geometry ⟨k, hk⟩).1, ?_⟩
  intro y hy
  rw [edge_left hk ((e_lt_w hk).le.trans hy.1) hy.2]
  push_cast
  rfl

theorem face_middle {k : ℕ} (hk : k < 5) : Face k L b (top k) mid ((k : ℤ)-2) := by
  refine ⟨(contact_geometry ⟨k, hk⟩).2, ?_⟩
  intro y hy
  rw [edge_middle hk hy.1 hy.2]
  push_cast
  rfl

theorem face_right (k : ℕ) : Face k b (C-L) mid e (-2) := by
  refine ⟨by decide +kernel, ?_⟩
  intro y hy
  rw [edge_right hy.1]
  push_cast
  rfl

namespace Face
variable {k d f u v : ℕ} {m : ℤ} (h : Face k d f u v m)
include h

theorem slope : (v : ℝ)-u = ((f : ℝ)-d)*m := by exact_mod_cast h.good.2.2.2.2

theorem endpoint : V v = V u + (m : ℝ)*(V f - V d) := by
  unfold V
  field_simp [U_pos.ne']
  linarith only [h.slope]

theorem edge {y : ℝ} (hy : y ∈ Icc (V d) (V f)) :
    rightEdge k y = along d f u v y / U := by
  have hf : (f : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.good.1.ne')
  rw [h.affine y hy, along, h.slope]
  unfold V
  field_simp [U_pos.ne']

theorem nonempty {y : ℝ} (hy : y ∈ Icc (V d) (V f)) : V L ≤ V C - Hk k y := by
  have hs : V e ≤ rightEdge k y := by
    rw [h.affine y hy]
    rcases le_total 0 (m : ℝ) with hm | hm
    · exact (V_mono.monotone h.good.2.1).trans
        (le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr hy.1)))
    · apply (V_mono.monotone h.good.2.2.1).trans
      rw [h.endpoint]
      exact add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 _) hm) _
  rw [e_eq, rightEdge] at hs
  linarith

theorem derivative {y : ℝ} (hy : y ∈ Ioo (V d) (V f)) : deriv (Hk k) y = -(m : ℝ)/2 := by
  have hg : HasDerivAt (fun t : ℝ => V C - (V u + (m : ℝ)*(t - V d) + V b)/2)
      (-(m : ℝ)/2) y := by
    simpa only [mul_one, neg_div] using
      (((((((hasDerivAt_id' y).sub_const (V d)).const_mul (m : ℝ)).const_add (V u)).add_const (V b)).div_const (2 : ℝ)).const_sub (V C))
  apply HasDerivAt.deriv
  apply hg.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht
  have he := h.affine t ht
  rw [rightEdge] at he
  linarith

end Face

/-- The t-slice of Ω_k in (6.6), with the true derivative of Hk.
A zero length interval represents an empty slice. -/
def contactRow (F : ℝ → ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  deriv (Hk k) y * ∫ t in V L..max (V L) (V C - Hk k y), F (2*t - V b) y

def contactDomain (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, ∫ y in (0 : ℝ)..V C - V L, contactRow F k y

theorem emptyRow (F : ℝ → ℝ → ℝ) {k : ℕ} (hk : k < 5) {y : ℝ} (hy : y ≤ V (w k)) :
    contactRow F k y = 0 := by
  rw [contactRow, max_eq_left (no_contact hk hy), intervalIntegral.integral_same, mul_zero]

theorem aboveRow (F : ℝ → ℝ → ℝ) (k : ℕ) {y : ℝ} (hy : V C - V L ≤ y) :
    contactRow F k y = 0 := by
  have h : y ≤ Hk k y := by
    unfold Hk Lattice.H Lattice.Astar
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [contactRow, max_eq_left (show V C - Hk k y ≤ V L by linarith),
    intervalIntegral.integral_same, mul_zero]

theorem Face.row {k d f u v : ℕ} {m : ℤ} (h : Face k d f u v m)
    (F : ℝ → ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (V d) (V f)) :
    contactRow F k y = (-(m : ℝ)/4) * ∫ x in V e..along d f u v y/U, F x y := by
  have he := h.edge (Ioo_subset_Icc_self hy)
  unfold rightEdge at he
  rw [contactRow, h.derivative hy, max_eq_right (h.nonempty (Ioo_subset_Icc_self hy)),
    intervalIntegral.integral_comp_mul_sub (fun x => F x y) (by norm_num : (2 : ℝ) ≠ 0) (V b),
    smul_eq_mul, he, ← e_eq]
  ring

theorem Face.integrable {k d f u v : ℕ} {m : ℤ} (h : Face k d f u v m)
    {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    IntervalIntegrable (contactRow F k) volume (V d) (V f) := by
  have hh : Continuous (fun y => ∫ x in V e..along d f u v y/U, F x y) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun y x => F x y)
    · exact hc.comp continuous_swap
    · unfold along
      fun_prop
  apply ((continuous_const.mul hh).intervalIntegrable _ _ :
    IntervalIntegrable (fun y => (-(m : ℝ)/4) * ∫ x in V e..along d f u v y/U, F x y)
      volume (V d) (V f)).congr_uIoo
  rw [uIoo_of_le (V_mono h.good.1).le]
  exact fun _ hy => (h.row F hy).symm

theorem Face.integral {k d f u v : ℕ} {m : ℤ} (h : Face k d f u v m)
    (i j : ℕ) :
    (∫ y in V d..V f, contactRow (kernel i j) k y) =
      (-(m : ℝ)/4) * stripIntegral i j d f e u v := by
  unfold stripIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le (V_mono h.good.1).le
  exact fun _ hy => h.row (kernel i j) hy

theorem empty_integrable (F : ℝ → ℝ → ℝ) {k : ℕ} (hk : k < 5) :
    IntervalIntegrable (contactRow F k) volume 0 (V (w k)) := by
  apply (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
  rw [uIoo_of_le (by unfold V; positivity : 0 ≤ V (w k))]
  exact fun _ hy => (emptyRow F hk hy.2.le).symm

theorem contact_integrable {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    {k : ℕ} (hk : k < 5) :
    IntervalIntegrable (contactRow F k) volume 0 (V C - V L) := by
  rw [← end_eq]
  exact (empty_integrable F hk).trans (((face_left hk).integrable hc).trans
    (((face_middle hk).integrable hc).trans ((face_right k).integrable hc)))

theorem integral_contact_row (i j : ℕ) {k : ℕ} (hk : k < 5) :
    (∫ y in (0 : ℝ)..V C - V L, contactRow (kernel i j) k y) =
      ((((k : ℝ)-6) * stripIntegral i j (w k) L e e (top k) +
       (2-(k : ℝ)) * stripIntegral i j L b e (top k) mid) +
       2 * stripIntegral i j b (C-L) e mid e) / 4 := by
  have hc : Continuous (Function.uncurry (kernel i j)) := by
    unfold kernel Function.uncurry
    fun_prop
  have he : (∫ y in (0 : ℝ)..V (w k), contactRow (kernel i j) k y) = 0 := by
    have h : 0 ≤ V (w k) := by unfold V; positivity
    exact (intervalIntegral.integral_congr_Ioo_of_le h
      (g := fun _ => (0 : ℝ)) (fun _ hy => emptyRow _ hk hy.2.le)).trans (by simp)
  have h1 := (face_left hk).integrable hc
  have h2 := (face_middle hk).integrable hc
  have h3 := (face_right k).integrable hc
  rw [← end_eq, ← intervalIntegral.integral_add_adjacent_intervals (empty_integrable _ hk)
    (h1.trans (h2.trans h3)), he, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3),
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3, (face_left hk).integral,
    (face_middle hk).integral, (face_right k).integral]
  push_cast
  ring

theorem contact_normal (i j : ℕ) : contactIntegral i j = contactDomain (kernel i j) := by
  unfold contactDomain contactIntegral
  rw [Finset.sum_congr rfl (fun k hk => integral_contact_row i j (Finset.mem_range.mp hk)),
    ← Finset.sum_div]
  conv_rhs => rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

#print axioms contact_normal

end Buchi.S6.Strips
