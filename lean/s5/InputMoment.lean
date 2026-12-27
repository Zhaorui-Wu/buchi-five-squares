import InputValues
import MomentDominant
import VanishingTestsValues

open Buchi.S7 Buchi.S10 Buchi.S11 Buchi.S11.Source06
namespace Buchi.S5.Input
noncomputable section

local notation "D" => Buchi.S10.degreeCap
local notation "scale" => (16*(M₁:ℝ))
local notation "c₀" => (invC:ℝ)⁻¹

private theorem four_le_dyadic (n : ℕ) (hn : 2 ≤ n) : 4 ≤ 2^n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hn

private theorem moment_c_small : c₀ ≤ 1/4 := by
  have hn : 4 ≤ invC := (four_le_dyadic 426000050684 (by decide)).trans_eq invC_eq.symm
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)

/-- The upper bound on a moment is at least one, so the log-plus
    truncation also gives the asserted saving for a zero moment. -/
theorem moment_log_bound (v t : ℤ) (h : ℝ) (hh : 0 < h)
    (hlarge : Real.exp (8*h/9) < (t : ℝ))
    (hv : |(v : ℝ)| ≤ (t : ℝ)*Real.exp (-2*c₀*h)) :
    intLogHeight v ≤ Real.log (t : ℝ) - 2*c₀*h := by
  have ht : 0 < (t : ℝ) := (Real.exp_pos _).trans hlarge
  have hlog := (Real.lt_log_iff_exp_lt ht).mpr hlarge
  rw [intLogHeight, Real.log_le_iff_le_exp (by positivity)]
  apply max_le
  · apply Real.one_le_exp_iff.mpr
    linarith only [hlog, hh, mul_le_mul_of_nonneg_right moment_c_small hh.le]
  · rw [sub_eq_add_neg, Real.exp_add, Real.exp_log ht, ← neg_mul, ← neg_mul]
    exact hv

/-- The successful shift and exclusion of short relations already provide
    all the moment data needed in the pre-prime input. -/
theorem input_moment (Y : Roots) (h : ℝ) (shift t : ℤ) (heq : t = T Y - shift)
    (hh : 0 < h) (hlarge : Real.exp (8*h/9) < (t : ℝ))
    (hsmall : intLogHeight t ≤ 2*h) (hshift : intLogHeight shift ≤ scale - 2)
    (hex : ∀ b : Slot → ℤ, (∀ i, |(b i : ℝ)| ≤ Real.exp (4*c₀*h)) →
      t ∣ ∑ i, b i*S Y^i.val → ∀ i, b i = 0)
    (hmargin : ((2*D+1 : ℕ):ℝ)^(2*D+2) * (D+1 : ℝ) < Real.exp (2*c₀*h))
    (happrox : MomentApprox) : Nonempty (Witness Y h) := by
  have ht' : 0 < (t : ℝ) := (Real.exp_pos _).trans hlarge
  have ht : 0 < t := by exact_mod_cast ht'
  have hlog := (Real.lt_log_iff_exp_lt ht').mpr hlarge
  have h₈ : 8/9 ≤ intLogHeight t / h := by
    rw [Tests.log_of_pos t ht, le_div_iff₀ hh]
    linarith only [hlog]
  obtain ⟨U,V,W,hU,hUt,hdet,hv⟩ :=
    moment_of_approx D t (S Y) c₀ h (by decide) ht hex hmargin happrox
  have hc (j : ℕ) (hj : j ≤ 2*D) :
      intLogHeight (V j) / h ≤ intLogHeight t / h - 2*c₀ := by
    rw [Tests.log_of_pos t ht, div_le_iff₀ hh, sub_mul, div_mul_cancel₀ _ hh.ne']
    exact moment_log_bound (V j) t h hh hlarge (hv j hj).2.1
  subst t
  exact ⟨⟨shift,U,V,W,hshift,ht,h₈,hsmall,hU,hUt,fun j hj => (hv j hj).1,
    hc,fun j hj => (hv j hj).2.2,hdet⟩⟩

#print axioms input_moment
end
end Buchi.S5.Input
