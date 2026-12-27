import MeanDefs

/-! §6. Stability of both signed integral operators in the uniform norm
on the nonnegative quadrant. No continuity of the empirical input is needed. -/
noncomputable section
open Set MeasureTheory
namespace Buchi.S6.Mean
open Strips

variable {F G : ℝ → ℝ → ℝ} {δ : ℝ}

private theorem interval_error {f g : ℝ → ℝ} {a c : ℝ} (ha : a ≤ c) (hc : c - a ≤ 54)
    (hδ : 0 ≤ δ) (hf : IntervalIntegrable f volume a c) (hg : IntervalIntegrable g volume a c)
    (h : ∀ x ∈ Icc a c, |f x - g x| ≤ δ) :
    |(∫ x in a..c, f x) - (∫ x in a..c, g x)| ≤ 54 * δ := by
  rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr ha), mul_comm]
    exact mul_le_mul_of_nonneg_right hc hδ
  · rw [uIoc_of_le ha]
    intro x hx
    exact h x (Ioc_subset_Icc_self hx)

private theorem slope_Hk {k : ℕ} (hk : k < 5) (y : ℝ) : |deriv (Hk k) y| ≤ 11 := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by norm_num)
  apply Filter.Eventually.of_forall
  intro x
  simp only [Real.norm_eq_abs]
  have h1 : |max (V L - x) 0 - max (V L - y) 0| ≤ |x-y| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have h2 : |Lattice.Astar (V L) (V b) x - Lattice.Astar (V L) (V b) y| ≤
      3/2 * |x-y| := by
    unfold Lattice.Astar
    apply (abs_max_sub_max_le_abs _ _ _).trans
    have h := abs_le.mp (abs_max_sub_max_le_abs x y (V L))
    have h' := abs_le.mp (le_refl |x-y|)
    apply abs_le.mpr
    constructor <;> linarith
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hk
  have h3 : |(k:ℝ) * (Lattice.Astar (V L) (V b) x - Lattice.Astar (V L) (V b) y)| ≤
      4 * (3/2 * |x-y|) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
  unfold Hk Lattice.H
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h3, abs_le.mp (le_refl |x-y|)]

def PlainReady (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, IntervalIntegrable (F x) volume 0 t) ∧
  ∀ g : ℝ → ℝ, Continuous g → ∀ t,
    IntervalIntegrable (fun x => ∫ y in 0..g x, F x y) volume 0 t

def ContactReady (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ y l u, IntervalIntegrable (fun t => F (2*t - V b) y) volume l u) ∧
  ∀ k < 5, IntervalIntegrable (contactRow F k) volume 0 (V C - V L)

theorem plainReady_of_continuous (hc : Continuous (Function.uncurry F)) : PlainReady F := by
  refine ⟨fun x t => (hc.uncurry_left x).intervalIntegrable _ _, ?_⟩
  intro g hg t
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hg).intervalIntegrable _ _

theorem contactReady_of_continuous (hc : Continuous (Function.uncurry F)) : ContactReady F := by
  refine ⟨?_, fun _ hk => contact_integrable hc hk⟩
  intro y l u
  exact (hc.comp (show Continuous (fun t : ℝ => (2*t - V b, y)) by fun_prop)).intervalIntegrable _ _

theorem noncontact_stable (hf : PlainReady F) (hg : PlainReady G)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → |F x y - G x y| ≤ δ) :
    |noncontact F - noncontact G| ≤ 1000000 * δ := by
  have hδ := (abs_nonneg _).trans (h 0 0 le_rfl le_rfl)
  have hb (a : ℝ) (g : ℝ → ℝ) (hgc : Continuous g) (ha : a ∈ Icc 0 54)
      (hb : ∀ x ∈ Icc 0 a, g x ∈ Icc 0 54) :
      |(∫ x in 0..a, ∫ y in 0..g x, F x y) - (∫ x in 0..a, ∫ y in 0..g x, G x y)| ≤
        54 * (54 * δ) := by
    apply interval_error ha.1 (by simpa using ha.2) (by positivity)
      (hf.2 g hgc a) (hg.2 g hgc a)
    intro x hx
    exact interval_error (hb x hx).1 (by simpa using (hb x hx).2) hδ (hf.1 x _) (hg.1 x _)
      (fun y hy => h x y hx.1 hy.1)
  have hc : (C : ℝ) / U = 54 := by norm_num [C, U]
  have hl : (L : ℝ) / U ∈ Icc (0 : ℝ) 54 := by norm_num [L, U]
  have hz : (z : ℝ) / U ∈ Icc (0 : ℝ) 54 := by norm_num [z, L, C, U]
  have ht : (C : ℝ) / U ∈ Icc (0 : ℝ) 54 := by rw [hc]; norm_num
  have tri (a : ℝ) (ha : a ∈ Icc 0 54) (x : ℝ) (hx : x ∈ Icc 0 a) :
      (C : ℝ) / U - x ∈ Icc (0:ℝ) 54 := by
    rw [hc]
    exact ⟨sub_nonneg.mpr (hx.2.trans ha.2), sub_le_self _ hx.1⟩
  have h1 := hb _ (fun x => (C : ℝ)/U - x) (continuous_const.sub continuous_id') ht (tri _ ht)
  have h2 := hb _ (fun x => (C : ℝ)/U - x) (continuous_const.sub continuous_id') hl (tri _ hl)
  have h3 := hb _ _ continuous_const hl (fun _ _ => hl)
  have h4 := hb _ _ continuous_const hl (fun _ _ => hz)
  unfold noncontact
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, abs_le.mp h4, hδ]

theorem contactDomain_stable (hf : ContactReady F) (hg : ContactReady G)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → |F x y - G x y| ≤ δ) :
    |contactDomain F - contactDomain G| ≤ 1000000 * δ := by
  have hδ := (abs_nonneg _).trans (h 0 0 le_rfl le_rfl)
  have hc : V C = 54 := by norm_num [V, C, U]
  have hl : 0 ≤ V L := by unfold V; positivity
  have hlen : 0 ≤ V C - V L := sub_nonneg.mpr (V_mono.monotone (by decide : L ≤ C))
  have hrow (k : ℕ) (hk : k < 5) (y : ℝ) (hy : 0 ≤ y) :
      |contactRow F k y - contactRow G k y| ≤ 11 * (54 * δ) := by
    have hH : 0 ≤ Hk k y := by unfold Hk Lattice.H Lattice.Astar; positivity
    have hw : max (V L) (V C - Hk k y) - V L ≤ 54 := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    unfold contactRow
    rw [← mul_sub, abs_mul]
    refine mul_le_mul (slope_Hk hk y)
      (interval_error (le_max_left _ _) hw hδ (hf.1 _ _ _) (hg.1 _ _ _) ?_)
      (abs_nonneg _) (by norm_num)
    intro t ht
    exact h _ _ (by linarith [ht.1, e_eq, show 0 ≤ V e by unfold V; positivity]) hy
  unfold contactDomain
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range 5, 54 * (11 * (54 * δ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact interval_error hlen (by linarith) (by positivity) (hf.2 k hk') (hg.2 k hk')
        (fun y hy => hrow k hk' y hy.1)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith only [hδ]

#print axioms noncontact_stable
#print axioms contactDomain_stable
end Buchi.S6.Mean
