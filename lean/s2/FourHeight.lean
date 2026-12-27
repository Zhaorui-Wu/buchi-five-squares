import FourDup

open Filter Real
open scoped Topology
namespace Buchi.S2
noncomputable section

/-- The reduced projective abscissa after a single doubling. -/
def fourDouble (c e : ℤ) (P : ℤ × ℤ) : ℤ × ℤ :=
  let U := num P.1 P.2 c e
  let V := den P.1 P.2 c e
  let g : ℤ := Int.gcd U V
  (U / g, V / g)

def fourLog (P : ℤ × ℤ) : ℝ := log (max P.1 P.2 : ℤ)

/-- The lower corrections are monotone; their supremum is the limit
    of the normalized uncorrected heights (see fourHeight_tendsto). -/
def fourHeight (A B c e : ℤ) : ℝ :=
  ⨆ n : ℕ, (fourLog ((fourDouble c e)^[n] (A,B)) - log 41472 / 3) / 4^n

private theorem height_control (h : ℕ → ℝ)
    (hs : ∀ n, 4 * h n ≤ log 41472 + h (n+1) ∧ h (n+1) ≤ log 169 + 4 * h n) :
    let M := ⨆ n : ℕ, (h n - log 41472 / 3) / 4^n
    (h 0 - log 41472 / 3 ≤ M ∧ M ≤ h 0 + log 169 / 3) ∧
    Tendsto (fun n => h n / 4^n) atTop (𝓝 M) := by
  let L (n : ℕ) := (h n - log 41472 / 3) / 4^n
  let U (n : ℕ) := (h n + log 169 / 3) / 4^n
  have hl : Monotone L := by
    apply monotone_nat_of_le_succ
    intro n
    unfold L
    rw [pow_succ, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (by linarith [(hs n).1]) (by positivity)
  have hu : Antitone U := by
    apply antitone_nat_of_succ_le
    intro n
    unfold U
    rw [pow_succ, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (by linarith [(hs n).2]) (by positivity)
  have hb (n : ℕ) : L n ≤ U 0 := by
    apply le_trans _ (hu (Nat.zero_le n))
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [log_nonneg (show (1 : ℝ) ≤ 41472 by norm_num),
      log_nonneg (show (1 : ℝ) ≤ 169 by norm_num)]
  have hbd : BddAbove (Set.range L) := ⟨U 0,by rintro _ ⟨n,rfl⟩; exact hb n⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [L] using le_ciSup hbd 0
  · simpa [L,U] using ciSup_le hb
  · have ht : Tendsto (fun n : ℕ => (log 41472 / 3) / 4^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa only [L, ← add_div, sub_add_cancel, add_zero] using
      (tendsto_atTop_ciSup hl hbd).add ht

private theorem max_pos {A B : ℤ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : IsCoprime A B) :
    (0 : ℝ) < (max A B : ℤ) := by
  suffices 0 < max A B by exact_mod_cast this
  by_contra! h
  obtain ⟨hA,hB⟩ := max_le_iff.mp h
  rw [le_antisymm hA ha, le_antisymm hB hb] at hab
  obtain ⟨u,v,he⟩ := hab
  norm_num at he

variable (A B c e : ℤ)
variable (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : IsCoprime A B)
    (hce : (c = 1 ∧ e = 4) ∨ (c = 1 ∧ e = 9) ∨ (c = 2 ∧ e = 6))
include ha hb hab hce

private theorem height_step (n : ℕ) :
    let h (i : ℕ) := fourLog ((fourDouble c e)^[i] (A,B))
    4 * h n ≤ log 41472 + h (n+1) ∧ h (n+1) ≤ log 169 + 4 * h n := by
  let P (i : ℕ) := (fourDouble c e)^[i] (A,B)
  have hn : 0 ≤ (P n).1 ∧ 0 ≤ (P n).2 ∧ IsCoprime (P n).1 (P n).2 := by
    induction n with
    | zero => exact ⟨ha,hb,hab⟩
    | succ n ih =>
      have r := fourDup_reduced _ _ c e ih.1 ih.2.1 ih.2.2 hce
      rw [show P (n+1) = fourDouble c e (P n) from Function.iterate_succ_apply' ..]
      exact ⟨r.2.1,r.2.2.1,r.2.2.2.1⟩
  let X := max (P n).1 (P n).2
  let Y := max (P (n+1)).1 (P (n+1)).2
  have r := fourDup_reduced _ _ c e hn.1 hn.2.1 hn.2.2 hce
  have hx : (0 : ℝ) < X := max_pos hn.1 hn.2.1 hn.2.2
  have hy : (0 : ℝ) < Y := by
    unfold Y
    rw [show P (n+1) = fourDouble c e (P n) from Function.iterate_succ_apply' ..]
    exact max_pos r.2.1 r.2.2.1 r.2.2.2.1
  have hi : X^4 ≤ 41472 * Y ∧ Y ≤ 169 * X^4 := by
    unfold Y
    rw [show P (n+1) = fourDouble c e (P n) from Function.iterate_succ_apply' ..]
    exact r.2.2.2.2
  have hl := log_le_log (pow_pos hx 4)
    (show (X : ℝ)^4 ≤ 41472 * Y by exact_mod_cast hi.1)
  have hu := log_le_log hy (show (Y : ℝ) ≤ 169 * (X : ℝ)^4 by exact_mod_cast hi.2)
  rw [log_pow, log_mul (by norm_num) hy.ne'] at hl
  rw [log_mul (by norm_num) (by positivity), log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hl hu
  exact ⟨hl,hu⟩

theorem fourHeight_bounds :
    log (max A B : ℤ) - log 41472 / 3 ≤ fourHeight A B c e ∧
    fourHeight A B c e ≤ log (max A B : ℤ) + log 169 / 3 :=
  (height_control (fun n => fourLog ((fourDouble c e)^[n] (A,B)))
    (height_step A B c e ha hb hab hce)).1

theorem fourHeight_tendsto :
    Tendsto (fun n : ℕ => fourLog ((fourDouble c e)^[n] (A,B)) / 4^n) atTop
      (𝓝 (fourHeight A B c e)) :=
  (height_control (fun n => fourLog ((fourDouble c e)^[n] (A,B)))
    (height_step A B c e ha hb hab hce)).2

theorem fourHeight_lt (hh : fourHeight A B c e < log 3) : max A B < 105 := by
  by_contra! h
  have hi := log_le_log (by norm_num : (0 : ℝ) < 105)
    (show (105 : ℝ) ≤ (max A B : ℤ) by exact_mod_cast h)
  have hn := log_lt_log (by norm_num : (0 : ℝ) < 3^3 * 41472)
    (by norm_num : (3 : ℝ)^3 * 41472 < 105^3)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at hn
  norm_num only [Nat.cast_ofNat] at hn
  linarith only [hi,hn,hh,(fourHeight_bounds A B c e ha hb hab hce).1]

/-- The limit scales exactly under the gcd-reduced doubling operation. -/
theorem fourHeight_dup :
    fourHeight (fourDouble c e (A,B)).1 (fourDouble c e (A,B)).2 c e =
      4 * fourHeight A B c e := by
  have r := fourDup_reduced A B c e ha hb hab hce
  apply tendsto_nhds_unique (fourHeight_tendsto (fourDouble c e (A,B)).1
    (fourDouble c e (A,B)).2 c e r.2.1 r.2.2.1 r.2.2.2.1 hce)
  have ht := (fourHeight_tendsto A B c e ha hb hab hce).comp (tendsto_add_atTop_nat 1)
  apply (ht.const_mul 4).congr'
  filter_upwards with n
  rw [Function.comp_apply, Function.iterate_succ_apply, pow_succ, Prod.mk.eta]
  field_simp

private theorem fourHeight_zero_of_double (hz : fourDouble c e (A,B) = (0,1)) :
    fourHeight A B c e = 0 := by
  obtain ⟨h₀,h₁⟩ : fourDouble c e (0,1) = (1,0) ∧ fourDouble c e (1,0) = (1,0) := by
    rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hd := fourHeight_dup A B c e ha hb hab hce
  have ht := fourHeight_dup 0 1 c e (by decide) (by decide) (by decide) hce
  have hi := fourHeight_dup 1 0 c e (by decide) (by decide) (by decide) hce
  rw [hz] at hd
  rw [h₀] at ht
  rw [h₁] at hi
  dsimp only at hd ht hi
  linarith only [hd,ht,hi]

omit ha hb hab hce

theorem fourHeight_two : fourHeight 2 1 1 4 = 0 :=
  fourHeight_zero_of_double 2 1 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fourHeight_three : fourHeight 3 1 1 9 = 0 :=
  fourHeight_zero_of_double 3 1 1 9 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fourHeight_six : 0 < fourHeight 6 1 2 6 ∧ fourHeight 6 1 2 6 < log 3 := by
  have h₆ := fourHeight_dup 6 1 2 6 (by decide) (by decide) (by decide) (by decide)
  have h₁ := fourHeight_dup 1 4 2 6 (by decide) (by decide) (by decide) (by decide)
  rw [show fourDouble 2 6 (6,1) = (1,4) by decide] at h₆
  rw [show fourDouble 2 6 (1,4) = (36481,3600) by decide] at h₁
  dsimp only at h₆ h₁
  have hb := fourHeight_bounds 36481 3600 2 6 (by decide) (by decide) (by decide) (by decide)
  rw [max_eq_left (by decide : (3600 : ℤ) ≤ 36481)] at hb
  have hlo := log_lt_log (by norm_num : (0 : ℝ) < 41472)
    (by norm_num : (41472 : ℝ) < 36481^3)
  have hhi := log_lt_log (by norm_num : (0 : ℝ) < 36481^3 * 169)
    (by norm_num : (36481 : ℝ)^3 * 169 < 3^48)
  rw [log_pow] at hlo
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at hhi
  norm_num only [Int.cast_ofNat, Nat.cast_ofNat] at hb hlo hhi
  constructor
  · linarith only [h₆,h₁,hb.1,hlo]
  · linarith only [h₆,h₁,hb.2,hhi]

#print axioms fourHeight_lt
#print axioms fourHeight_two
#print axioms fourHeight_three
#print axioms fourHeight_six

end
end Buchi.S2
