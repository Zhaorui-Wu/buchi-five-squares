import FourHeight
import FourRational

open Filter Real
open scoped Topology
namespace Buchi.S2
noncomputable section

def FourKind.initial (r : FourKind) (a b : ℚ) : ℤ × ℤ :=
  ((r.x a b).num, (r.x a b).den)

def FourKind.orbit (r : FourKind) (a b : ℚ) (n : ℕ) : ℤ × ℤ :=
  (fourDouble r.c r.e)^[n] (r.initial a b)

def FourKind.height (r : FourKind) (a b : ℚ) : ℝ :=
  fourHeight (r.x a b).num (r.x a b).den r.c r.e

theorem FourKind.limit (r : FourKind) (a b : ℚ) :
    Tendsto (fun n : ℕ => fourLog (r.orbit a b n) / 4^n) atTop (𝓝 (r.height a b)) :=
  fourHeight_tendsto _ _ _ _ (r.x_nonneg a b) (Int.natCast_nonneg _)
    (r.x a b).isCoprime_num_den r.parameters

theorem FourKind.reference (r : FourKind) :
    0 ≤ fourHeight r.k 1 r.c r.e ∧ fourHeight r.k 1 r.c r.e < log 3 := by
  have hp : 0 < log 3 := log_pos (by norm_num)
  cases r with
  | consecutive =>
    change 0 ≤ fourHeight 2 1 1 4 ∧ fourHeight 2 1 1 4 < log 3
    rw [fourHeight_two]
    exact ⟨le_rfl,hp⟩
  | symmetric =>
    change 0 ≤ fourHeight 3 1 1 9 ∧ fourHeight 3 1 1 9 < log 3
    rw [fourHeight_three]
    exact ⟨le_rfl,hp⟩
  | asymmetric => exact ⟨fourHeight_six.1.le, fourHeight_six.2⟩

variable (r : FourKind) (a u v b t : ℚ)
    (hu : u^2 = a^2 + t) (hv : v^2 = a^2 + r.j*t) (hb : b^2 = a^2 + r.last*t)
include hu hv hb

/-- Rational nonconstant progressions on the selected indices have
    normalized duplication height at least log 3. -/
theorem four_height_gap (ht : t ≠ 0) : log 3 ≤ r.height a b := by
  by_contra! hh
  exact ht (four_rat_endpoint r a u v b t hu hv hb
    (fourHeight_lt _ _ _ _ (r.x_nonneg a b) (Int.natCast_nonneg _)
      (r.x a b).isCoprime_num_den r.parameters hh))

/-- The last numerical step after applying a quadratic height law to a
    relation dP = nT. Here d and n are the actual integer multipliers. -/
theorem four_height_relation (d n : ℤ) (hd : 0 < d) (hn : |n| ≤ d)
    (h : (d:ℝ)^2 * r.height a b = (n:ℝ)^2 * fourHeight r.k 1 r.c r.e) :
    t = 0 := by
  by_contra ht
  have hn' : (n:ℝ)^2 ≤ (d:ℝ)^2 := by
    exact_mod_cast sq_le_sq.mpr (hn.trans (le_abs_self d))
  have hh : r.height a b ≤ fourHeight r.k 1 r.c r.e :=
    le_of_mul_le_mul_left (h.trans_le (mul_le_mul_of_nonneg_right hn' r.reference.1))
      (by positivity : (0:ℝ) < (d:ℝ)^2)
  exact (four_height_gap r a u v b t hu hv hb ht).not_gt (hh.trans_lt r.reference.2)

/-- A bounded doubling orbit, in particular a finite one, has height zero. -/
theorem four_bounded_orbit (H : ℝ) (h : ∀ n, fourLog (r.orbit a b n) ≤ H) : t = 0 := by
  have hz : Tendsto (fun n : ℕ => H / 4^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h0 : r.height a b ≤ 0 := le_of_tendsto_of_tendsto (r.limit a b) hz
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (h n) (by positivity))
  by_contra ht
  exact (log_pos (by norm_num : (1:ℝ) < 3)).not_ge
    ((four_height_gap r a u v b t hu hv hb ht).trans h0)

theorem four_finite_orbit (h : (Set.range (r.orbit a b)).Finite) : t = 0 := by
  obtain ⟨H,hH⟩ := (h.image fourLog).bddAbove
  exact four_bounded_orbit r a u v b t hu hv hb H
    (fun n => hH ⟨_,⟨n,rfl⟩,rfl⟩)

#print axioms four_height_relation
#print axioms four_finite_orbit
end
end Buchi.S2
