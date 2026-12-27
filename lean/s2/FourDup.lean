import Duplication

namespace Buchi.S2

variable (A B c e : ℤ)

theorem fourDup_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hce : (c = 1 ∧ e = 4) ∨ (c = 1 ∧ e = 9) ∨ (c = 2 ∧ e = 6)) :
    0 ≤ num A B c e ∧ 0 ≤ den A B c e := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold den
  rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity

/-- Raw duplication heights, including the point at infinity.
    In each row U + V dominates A^4 + B^4 coefficient by coefficient. -/
theorem fourDup (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hce : (c = 1 ∧ e = 4) ∨ (c = 1 ∧ e = 9) ∨ (c = 2 ∧ e = 6)) :
    (max A B)^4 ≤ 2 * max (num A B c e) (den A B c e) ∧
    max (num A B c e) (den A B c e) ≤ 169 * (max A B)^4 := by
  let H := max A B
  have hA : A ≤ H := le_max_left _ _
  have hB : B ≤ H := le_max_right _ _
  have hH := ha.trans hA
  constructor
  · calc
      (max A B)^4 ≤ A^4 + B^4 := by
        cases le_total A B with
        | inl h => rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
        | inr h => rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ num A B c e + den A B c e := by
        rw [← sub_nonneg]
        unfold num den
        rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring_nf <;> positivity
      _ ≤ _ := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · obtain ⟨hc,hc',he,he',hprod⟩ :
        0 ≤ c ∧ c ≤ 2 ∧ 0 ≤ e ∧ e ≤ 9 ∧ c*e ≤ 12 := by
      rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    apply max_le
    · have h₁ : A^2 ≤ H^2 := by gcongr
      have h₂ : c*e*B^2 ≤ 12*H^2 := by gcongr
      have h₃ : 0 ≤ c*e*B^2 := by positivity
      calc
        num A B c e ≤ (13 * H^2)^2 :=
          sq_le_sq' (by linarith only [h₂, sq_nonneg H, sq_nonneg A])
            (by linarith only [h₁, h₃, sq_nonneg H])
        _ = 169 * H^4 := by ring
    · calc
        den A B c e ≤ 4*H*H*(H+2*H)*(H+9*H) := by unfold den; gcongr
        _ = 120 * H^4 := by ring
        _ ≤ 169 * H^4 := by gcongr; norm_num

/-- Any common positive factor is small enough to retain the same
    fourth-power lower bound with the constant 41472 after cancellation. -/
theorem fourDup_common (g : ℤ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : IsCoprime A B)
    (hce : (c = 1 ∧ e = 4) ∨ (c = 1 ∧ e = 9) ∨ (c = 2 ∧ e = 6))
    (hg : 0 < g) (hn : g ∣ num A B c e) (hd : g ∣ den A B c e) :
    (max A B)^4 * g ≤ 41472 * max (num A B c e) (den A B c e) := by
  obtain ⟨hp,hu⟩ : 0 < bound c e ∧ bound c e ≤ 20736 := by
    rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hle := (Int.le_of_dvd hp (commonDivisor A B c e g hab hn hd)).trans hu
  have h0 := (fourDup_nonneg A B c e ha hb hce).1.trans (le_max_left _ (den A B c e))
  calc
    _ ≤ (2 * max (num A B c e) (den A B c e)) * 20736 :=
      mul_le_mul (fourDup A B c e ha hb hce).1 hle hg.le (by positivity)
    _ = _ := by ring

/-- Reduction by the gcd gives another nonnegative coprime pair, so the
    estimates can be iterated even if one of the coordinates vanishes. -/
theorem fourDup_reduced (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : IsCoprime A B)
    (hce : (c = 1 ∧ e = 4) ∨ (c = 1 ∧ e = 9) ∨ (c = 2 ∧ e = 6)) :
    let g : ℤ := Int.gcd (num A B c e) (den A B c e)
    let U := num A B c e / g
    let V := den A B c e / g
    0 < g ∧ 0 ≤ U ∧ 0 ≤ V ∧ IsCoprime U V ∧
      (max A B)^4 ≤ 41472 * max U V ∧ max U V ≤ 169 * (max A B)^4 := by
  intro g U V
  have hn : g ∣ num A B c e := Int.gcd_dvd_left _ _
  have hd : g ∣ den A B c e := Int.gcd_dvd_right _ _
  have hbnd : bound c e ≠ 0 := by
    rcases hce with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hg : 0 < g := lt_of_le_of_ne (Int.natCast_nonneg _)
    (ne_zero_of_dvd_ne_zero hbnd (commonDivisor A B c e g hab hn hd)).symm
  obtain ⟨hn0,hd0⟩ := fourDup_nonneg A B c e ha hb hce
  have hu : 0 ≤ U := Int.ediv_nonneg hn0 hg.le
  have hm : max U V * g = max (num A B c e) (den A B c e) := by
    rw [max_mul_of_nonneg _ _ hg.le, Int.ediv_mul_cancel hn, Int.ediv_mul_cancel hd]
  refine ⟨hg,hu,Int.ediv_nonneg hd0 hg.le,?_,?_,?_⟩
  · exact isCoprime_div_gcd_div_gcd_of_gcd_ne_zero
      (p := num A B c e) (q := den A B c e) hg.ne'
  · apply le_of_mul_le_mul_right _ hg
    rw [mul_assoc, hm]
    exact fourDup_common A B c e g ha hb hab hce hg hn hd
  · calc
      max U V ≤ max U V * g := le_mul_of_one_le_right
        (hu.trans (le_max_left _ _)) (by omega)
      _ = max (num A B c e) (den A B c e) := hm
      _ ≤ _ := (fourDup A B c e ha hb hce).2

#print axioms fourDup_reduced
end Buchi.S2
