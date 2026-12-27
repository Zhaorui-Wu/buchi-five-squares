import MeanDefs

/-! The strict horizontal cut in each contact row and the primitive of
the resulting difference of positive parts. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Mean
open Strips

theorem side_integrable (a b y l u : ℝ) :
    IntervalIntegrable (fun t => side a b (2*t - V Strips.b) y) volume l u := by
  apply Antitone.intervalIntegrable
  intro p q hpq
  simp only [side]
  split_ifs <;> grind

private theorem side_length {a b l u y : ℝ} (hy : b ≤ y) (h : l ≤ u) :
    (∫ t in l..u, side a b (2*t - V Strips.b) y) =
      (u-l) - max (u - max l ((a + V Strips.b)/2)) 0 := by
  let x := (a + V Strips.b)/2
  have left (d : ℝ) (hl : l ≤ d) (hd : d ≤ x) :
      (∫ t in l..d, side a b (2*t - V Strips.b) y) = d-l := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hl (g := fun _ => (1:ℝ)) (by
      intro t ht
      exact if_pos ⟨by unfold x at hd; linarith [ht.2], hy⟩)]
    simp
  have right (d : ℝ) (hd : x ≤ d) (hu : d ≤ u) :
      (∫ t in d..u, side a b (2*t - V Strips.b) y) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hu (g := fun _ => (0:ℝ)) (by
      intro t ht
      apply if_neg
      intro hg
      unfold x at hd
      linarith [hg.1, ht.1])]
    simp
  rcases le_total x l with hx | hx
  · rw [right l hx h, max_eq_left hx, max_eq_left (sub_nonneg.mpr h), sub_self]
  rw [max_eq_right hx]
  rcases le_total u x with hu | hu
  · rw [left u h hu, max_eq_right (sub_nonpos.mpr hu), sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (side_integrable a b y l x)
      (side_integrable a b y x u), left x hx le_rfl, right x le_rfl hu,
      max_eq_left (sub_nonneg.mpr hu)]
  unfold x
  ring

def clipped (a : ℝ) : ℝ := max (V L) (min (V C) ((a + V Strips.b)/2))

def width (a h : ℝ) : ℝ :=
  max (V C - V L - h) 0 - max (V C - clipped a - h) 0

def potential (a : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  Lattice.D2 (V C) (V L) (V Strips.b) a (Hk k y)

theorem side_row (a b : ℝ) (k : ℕ) {y : ℝ} (hy : b ≤ y) (hy' : 0 ≤ y) :
    contactRow (side a b) k y = deriv (Hk k) y * width a (Hk k y) := by
  have hn : 0 ≤ Hk k y := Lattice.H_nonneg hy' k
  rw [contactRow, side_length hy (le_max_left _ _), width, clipped]
  congr 1
  have ht : V L ≤ V C := V_mono.monotone (by decide)
  generalize Hk k y = h at *
  generalize (a + V Strips.b)/2 = x
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem side_row_zero (a b : ℝ) (k : ℕ) {y : ℝ} (hy : y < b) :
    contactRow (side a b) k y = 0 := by simp [contactRow, side, not_le.mpr hy]

theorem triangle_deriv (x : ℝ) : HasDerivAt Lattice.triangle (max x 0) x := by
  have h : Lattice.triangle = fun u => ∫ t in (0:ℝ)..u, max t 0 := by
    funext u
    rcases le_total 0 u with hu | hu
    · rw [intervalIntegral.integral_congr_Ioo_of_le hu (g := fun t => t)
          (fun _ ht => max_eq_left ht.1.le), integral_id]
      simp [Lattice.triangle, max_eq_left hu]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr_Ioo_of_le hu
          (g := fun _ => 0) (fun _ ht => max_eq_right ht.2.le)]
      simp [Lattice.triangle, max_eq_right hu]
  rw [h]
  exact ((show Continuous (fun t : ℝ => max t 0) by fun_prop).integral_hasStrictDerivAt 0 x).hasDerivAt

end Buchi.S6.Mean
