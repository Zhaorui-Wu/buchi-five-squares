import Mathlib

/-! The small-frequency box is orthogonal along a cyclic orbit whenever
there is no short integral relation modulo its period. -/

open scoped ComplexConjugate
open ZMod Finset

namespace Buchi.S5.Dual
noncomputable section

variable {t : ℕ} [NeZero t]

private lemma fourier_pair (a b : ℂ) (r s : ZMod t) :
    (∑ u : ZMod t, (a * stdAddChar (r*u)) * conj (b * stdAddChar (s*u))) =
      if r = s then (t:ℂ)*(a*conj b) else 0 := by
  have hc (x : ZMod t) : conj (stdAddChar x) = stdAddChar (-x) := by
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
    simp only [stdAddChar_apply, Circle.norm_coe]
  have he (u : ZMod t) :
      (a * stdAddChar (r*u)) * conj (b * stdAddChar (s*u)) =
        (a * conj b) * stdAddChar ((r-s)*u) := by
    rw [map_mul (starRingEnd ℂ), hc, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [he]
  rw [← mul_sum]
  split_ifs with h
  · simp [h, ZMod.card, mul_comm]
  · rw [show (∑ u : ZMod t, stdAddChar ((r-s)*u)) = 0 from
        AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar t (sub_ne_zero.mpr h)),mul_zero]

theorem mean_square {ι : Type} [Fintype ι] (f : ι → ZMod t) (hf : Function.Injective f)
    (a : ι → ℂ) :
    ∑ u : ZMod t, ‖∑ i, a i * stdAddChar (f i*u)‖ ^ 2 = (t:ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  classical
  have e (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, e, map_sum]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [fourier_pair, hf.eq_iff]
  simp

abbrev Box (l s : ℕ) := Fin l → Fin (2*s+1)

variable {l s : ℕ}

def freq (z : Fin l → ℤ) (q : Box l s) : ZMod t :=
  ∑ i, (q i).val * (z i : ZMod t)

def NoShort (t s : ℕ) (z : Fin l → ℤ) :=
  ∀ b : Fin l → ℤ, (∀ i, |b i| ≤ 2*(s:ℤ)) → (t:ℤ) ∣ ∑ i, b i*z i → ∀ i, b i = 0

omit [NeZero t] in
theorem freq_inj {z : Fin l → ℤ} (h : NoShort t s z) :
    Function.Injective (freq (t:=t) (s:=s) z) := by
  intro q r hqr
  have hh := h (fun i => ((q i).val:ℤ) - (r i).val) (by
    intro i
    rw [abs_le]
    constructor <;> omega) (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp_rw [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr hqr)
  funext i
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp (hh i))

theorem char_sum {ι : Type} (v : ι → ZMod t) (S : Finset ι) :
    (∏ i ∈ S, stdAddChar (v i)) = stdAddChar (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, AddChar.map_add_eq_mul]

def wave (z a : Fin l → ℤ) (u : ZMod t) (i : Fin l) : ZMod t :=
  (z i : ZMod t)*u - a i

def pulse (w : Fin (2*s+1) → ℝ) (v : ZMod t) : ℂ :=
  ∑ j, (w j : ℂ) * stdAddChar ((j.val : ZMod t)*v)

theorem tensor_mean {z : Fin l → ℤ} (h : NoShort t s z) (a : Fin l → ℤ)
    (w : Fin l → Fin (2*s+1) → ℝ) :
    (∑ u : ZMod t, ‖∏ i, pulse (w i) (wave z a u i)‖^2) =
      (t:ℝ) * ∏ i, ∑ j, (w i j)^2 := by
  let c (q : Box l s) : ℂ :=
    (∏ i, (w i (q i) : ℂ)) * stdAddChar (-(freq (t:=t) a q))
  have step (u : ZMod t) :
      (∏ i, pulse (w i) (wave z a u i)) =
      ∑ q : Box l s, c q * stdAddChar (freq z q*u) := by
    unfold pulse
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro q _
    rw [prod_mul_distrib, char_sum]
    unfold c
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    unfold wave freq
    simp_rw [mul_sub, ← mul_assoc, sum_sub_distrib, sum_mul, sub_eq_neg_add]
  have sc (q : Box l s) : ‖c q‖^2 = ∏ i, (w i (q i))^2 := by
    simp only [c, norm_mul, stdAddChar_apply, Circle.norm_coe, mul_one, norm_prod,
      Complex.norm_real, Real.norm_eq_abs, ← prod_pow, sq_abs]
  simp_rw [step, mean_square _ (freq_inj h), sc]
  rw [Fintype.prod_sum]

#print axioms tensor_mean
end
end Buchi.S5.Dual
