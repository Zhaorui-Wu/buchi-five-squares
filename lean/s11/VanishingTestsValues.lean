import VanishingTestsCaps

open Buchi.S7
namespace Buchi.S11.Tests
noncomputable section
open Source06

local notation "L" => (16 * (M₁ : ℝ))

theorem log_of_pos (z : ℤ) (hz : 0 < z) : intLogHeight z = Real.log (z:ℝ) := by
  have h1 : 1 ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
  rw [intLogHeight,abs_of_nonneg (zero_le_one.trans h1),max_eq_right h1]

theorem log_signed (x y : ℤ) (hx : 0 < x) (hy : y ≠ 0) :
    0 < (if decide (x*y < 0) then -(x*y) else x*y) ∧
    intLogHeight (if decide (x*y < 0) then -(x*y) else x*y) =
      intLogHeight x + intLogHeight y := by
  have hn := mul_ne_zero hx.ne' hy
  have hs : (if decide (x*y < 0) then -(x*y) else x*y) = |x*y| := by
    simp only [decide_eq_true_eq]
    split
    · exact (abs_of_neg ‹_›).symm
    · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm
  rw [hs]
  have hy' : 1 ≤ |(y:ℝ)| := by
    have hp : 0 < |y| := abs_pos.mpr hy
    exact_mod_cast (show (1:ℤ) ≤ |y| by omega)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  refine ⟨abs_pos.mpr hn,?_⟩
  rw [log_of_pos _ (abs_pos.mpr hn),Int.cast_abs,Int.cast_mul,abs_mul,abs_of_pos hx',
    Real.log_mul hx'.ne' (zero_lt_one.trans_le hy').ne',log_of_pos x hx,intLogHeight,
    max_eq_right hy']

theorem log_nonneg (z : ℤ) : 0 ≤ intLogHeight z := Real.log_nonneg (le_max_left _ _)

/-- Arithmetic conditions after the independent coefficient checks. -/
def Pass (h : ℝ) (z : Fin 10 → ℤ) (g : Fin 10 → ℕ) (cap : ℝ) : Prop :=
  (∀ f, g f ≤ primeK ∧ 0 < z f ∧ intLogHeight (z f) ≤ L*h/4) ∧
  Pairwise (fun f f' => IsCoprime (z f) (z f')) ∧
  0 ≤ cap ∧ cap + 1 / (primeK : ℝ) ≤
    ∑ f, g f * (intLogHeight (z f) / (L*h))

theorem height_le {h : ℝ} (hh : 0 < h) : 4*h ≤ L*h/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  linarith only [mul_le_mul_of_nonneg_right scale_ge hh.le]

private theorem ratio (b a h : ℝ) : b * (a / (L*h)) = b * (a/h) / L := by
  rw [mul_comm L, ← div_div, mul_div_assoc]

theorem padded (h : ℝ) (hh : 0 < h) (z : ℤ) (g : ℕ) (a : ℝ)
    (hz : 0 < z) (hg : g ≤ primeK) (hw : intLogHeight z / h ≤ 4)
    (ha : 0 ≤ a) (hcap : a + 1 ≤ (g:ℝ) * (intLogHeight z / h)) :
    Pass h (fun f => if f = 0 then z else 1) (fun f => if f = 0 then g else 0)
      (a / L) := by
  have hle := height_le hh
  refine ⟨?_,?_,div_nonneg ha scale_pos.le,?_⟩
  · intro f
    by_cases hf : f = 0
    · simp only [ite_eq_left hf]
      exact ⟨hg,hz,((div_le_iff₀ hh).mp hw).trans hle⟩
    · simp only [ite_eq_right hf]
      refine ⟨Nat.zero_le _,one_pos,?_⟩
      rw [log_of_pos _ one_pos,Int.cast_one,Real.log_one]
      exact (show 0 ≤ 4*h by positivity).trans hle
  · intro f f' hne
    by_cases hf : f = 0
    · have hf' : f' ≠ 0 := fun h' => hne (hf.trans h'.symm)
      exact ⟨0,1,by simp [hf']⟩
    · exact ⟨1,0,by simp [hf]⟩
  · rw [Finset.sum_eq_single (0 : Fin 10)]
    · simp only
      rw [ratio]
      exact slack hcap
    · intro f _ hf
      simp [hf]
    · simp

theorem first (h W : ℝ) (hh : 0 < h) (z : Fin 10 → ℤ)
    (hpos : ∀ f, 0 < z f)
    (hcop : Pairwise (fun i j => IsCoprime (z i) (z j)))
    (hsize : ∀ f, (z f : ℝ) ≤ Real.exp (2*h))
    (hW : W = ∑ f, intLogHeight (z f) / h) (hW₀ : 3 ≤ W) :
    Pass h z (fun _ => divisorOrder) (((divisorOrder:ℝ)*W-1) / L) := by
  have hd : (1:ℝ) ≤ divisorOrder := by exact_mod_cast power_bounds.1
  have hb : 0 ≤ (divisorOrder:ℝ)*W-1 := by
    linarith only [mul_le_mul_of_nonneg_right hd (by linarith only [hW₀] : 0 ≤ W),hW₀]
  refine ⟨?_,hcop,div_nonneg hb scale_pos.le,?_⟩
  · intro f
    refine ⟨power_bounds.2.1,hpos f,?_⟩
    rw [log_of_pos _ (hpos f)]
    have he := Real.log_le_log (by exact_mod_cast hpos f : 0 < (z f : ℝ)) (hsize f)
    rw [Real.log_exp] at he
    exact he.trans ((by linarith only [hh] : 2*h ≤ 4*h).trans (height_le hh))
  · simp only [ratio]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hW]
    exact slack (by rw [sub_add_cancel])

#print axioms padded
#print axioms first
end
end Buchi.S11.Tests
