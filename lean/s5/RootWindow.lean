import Std

/-!
Integer geometry of the five roots at the start of §5. All heights in
this file are actual (not logarithmic) heights. No algebraic or analytic
hypothesis is needed for the estimates.
-/
namespace Buchi.S5

abbrev Roots := Fin 5 → Nat

/-- Second differences of the squares. The subtraction is in the integers. -/
def SecondDiff (Y : Roots) : Prop :=
  (Y 2 : Int)^2 - 2*(Y 1 : Int)^2 + (Y 0 : Int)^2 = 2 ∧
  (Y 3 : Int)^2 - 2*(Y 2 : Int)^2 + (Y 1 : Int)^2 = 2 ∧
  (Y 4 : Int)^2 - 2*(Y 3 : Int)^2 + (Y 2 : Int)^2 = 2

def T (Y : Roots) : Int := (Y 0 : Int)^2
def S (Y : Roots) : Int := (Y 1 : Int)^2 - T Y - 1

variable {Y : Roots} {H : Nat}

private theorem marks (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem SecondDiff.rev (h : SecondDiff Y) : SecondDiff (fun i => Y i.rev) := by
  obtain ⟨h₂,h₃,h₄⟩ := h
  change (Y 2 : Int)^2 - 2*(Y 3 : Int)^2 + (Y 4 : Int)^2 = 2 ∧
    (Y 1 : Int)^2 - 2*(Y 2 : Int)^2 + (Y 3 : Int)^2 = 2 ∧
    (Y 0 : Int)^2 - 2*(Y 1 : Int)^2 + (Y 2 : Int)^2 = 2
  omega

theorem SecondDiff.formula (h : SecondDiff Y) (i : Fin 5) :
    (Y i : Int)^2 = T Y + (i.val : Int) * S Y + (i.val : Int)^2 := by
  obtain ⟨h₂,h₃,h₄⟩ := h
  unfold S T
  rcases marks i with rfl|rfl|rfl|rfl|rfl
  · change _ = _ + 0 * _ + (0 : Int)
    omega
  · change _ = _ + 1 * _ + (1 : Int)
    omega
  · change _ = _ + 2 * _ + (4 : Int)
    omega
  · change _ = _ + 3 * _ + (9 : Int)
    omega
  · change _ = _ + 4 * _ + (16 : Int)
    omega

theorem SecondDiff.endpoints (h : SecondDiff Y) :
    4*(Y 1 : Int)^2 = 3*T Y + (Y 4 : Int)^2 - 12 ∧
    4*(Y 2 : Int)^2 = 2*T Y + 2*(Y 4 : Int)^2 - 16 ∧
    4*(Y 3 : Int)^2 = T Y + 3*(Y 4 : Int)^2 - 12 := by
  obtain ⟨h₂,h₃,h₄⟩ := h
  unfold T
  omega

theorem SecondDiff.slope (h : SecondDiff Y) :
    4*S Y = (Y 4 : Int)^2 - T Y - 16 := by
  obtain ⟨h₂,h₃,h₄⟩ := h
  unfold S T
  omega

private theorem sq_mono {a b : Nat} (h : a ≤ b) : (a:Int)^2 ≤ (b:Int)^2 :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_left h 2)

private theorem sq_nonneg (a : Nat) : 0 ≤ (a:Int)^2 := Int.natCast_nonneg (a^2)

private theorem two_sq (a : Nat) : ((2*a : Nat) : Int)^2 = 4*(a:Int)^2 := by
  rw [← Int.natCast_pow, Nat.mul_pow, Int.natCast_mul]
  rfl

private theorem three_sq (a : Nat) : ((3*a : Nat) : Int)^2 = 9*(a:Int)^2 := by
  rw [← Int.natCast_pow, Nat.mul_pow, Int.natCast_mul]
  rfl

private theorem large_sq (hh : 100 ≤ H) : 100*(H:Int) ≤ (H:Int)^2 := by
  have h := Nat.mul_le_mul_right H hh
  rw [← Nat.pow_two] at h
  exact Int.ofNat_le.mpr h

/-- Distinct nonnegative integers have square gap at least their sum. -/
theorem square_gap {a b : Nat} (h : a < b) :
    (a:Int)^2 + a + b ≤ (b:Int)^2 := by
  have hp := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (b:Int) - a by omega)
    (show (0:Int) ≤ (a:Int) + b by omega)
  grind

/-- An attained height must occur at an endpoint. -/
theorem SecondDiff.max_endpoint (h : SecondDiff Y) (hle : ∀ i, Y i ≤ H)
    (hm : ∃ i, Y i = H) : Y 0 = H ∨ Y 4 = H := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨h₁,h₂,h₃⟩ := h.endpoints
  have h₀ : T Y ≤ (H : Int)^2 := sq_mono (hle 0)
  have h₄ := sq_mono (hle 4)
  rcases marks i with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl hi
  · rw [hi] at h₁; omega
  · rw [hi] at h₂; omega
  · rw [hi] at h₃; omega
  · exact Or.inr hi

theorem SecondDiff.orient (h : SecondDiff Y) (hle : ∀ i, Y i ≤ H)
    (hm : ∃ i, Y i = H) :
    ∃ Z : Roots, (Z = Y ∨ Z = fun i => Y i.rev) ∧ SecondDiff Z ∧
      (∀ i, Z i ≤ H) ∧ Z 4 = H := by
  rcases h.max_endpoint hle hm with h₀|h₄
  · exact ⟨fun i => Y i.rev, Or.inr rfl, h.rev, fun i => hle i.rev, h₀⟩
  · exact ⟨Y, Or.inl rfl, h, hle, h₄⟩

theorem SecondDiff.root_lower (h : SecondDiff Y) (hl : Y 4 = H)
    (hh : 100 ≤ H) (i : Fin 5) (hi : 0 < i) : H ≤ 3 * Y i := by
  have hbound : (H:Int)^2 ≤ 4*(Y i : Int)^2 + 16 := by
    obtain ⟨h₁,h₂,h₃⟩ := h.endpoints
    have h₀ : 0 ≤ T Y := sq_nonneg _
    have h₄ := sq_nonneg H
    rw [hl] at h₁ h₂ h₃
    rcases marks i with rfl|rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    · omega
    · rw [hl]; omega
  by_cases hle : H ≤ 3 * Y i
  · exact hle
  have hm := sq_mono (show 3*Y i ≤ H by omega)
  rw [three_sq] at hm
  have := large_sq hh
  omega

/-- The difference of the squares H² and (2Y₁)² is 12−3T. Unless
T = 4 the two roots are distinct, so the square gap controls T. -/
theorem SecondDiff.T_gap (h : SecondDiff Y) (hl : Y 4 = H)
    (hh : 100 ≤ H) (hne : T Y ≠ 4) : (H:Int) + 12 ≤ 3*T Y := by
  have he := h.endpoints.1
  rw [hl, ← two_sq] at he
  have hn : 0 ≤ T Y := sq_nonneg _
  have hd : 2*Y 1 ≠ H := by
    intro hd
    rw [hd] at he
    omega
  by_cases hlt : 2*Y 1 < H
  · have := square_gap hlt
    omega
  · have := square_gap (show H < 2*Y 1 by omega)
    omega

theorem SecondDiff.T_lower (h : SecondDiff Y) (hl : Y 4 = H)
    (hh : 100 ≤ H) (hne : T Y ≠ 4) : (H:Int) ≤ 4*T Y := by
  have := h.T_gap hl hh hne
  omega

theorem SecondDiff.first_pos (h : SecondDiff Y) (hl : Y 4 = H)
    (hh : 100 ≤ H) : 0 < Y 0 := by
  by_cases hz : Y 0 = 0
  · have ht : T Y = 0 := by rw [T, hz]; rfl
    have := h.T_lower hl hh (by omega)
    omega
  · omega

theorem SecondDiff.S_upper (h : SecondDiff Y) (hl : Y 4 = H) (h₀ : Y 0 ≤ H) :
    4 * (S Y).natAbs ≤ H^2 + 16 := by
  have hs := h.slope
  rw [hl, ← Int.natCast_pow] at hs
  have hmin : 0 ≤ T Y := sq_nonneg _
  have hmax : T Y ≤ (H^2 : Nat) := sq_mono h₀
  rcases Int.natAbs_eq (S Y) with hp|hn <;> omega

/-- A slope smaller than H/4 in absolute value would force Y₁=Y₀.
Then the next square exceeds Y₀² by exactly two. -/
theorem SecondDiff.S_lower (h : SecondDiff Y) (hl : Y 4 = H)
    (hh : 100 ≤ H) : H ≤ 4 * (S Y).natAbs := by
  by_cases hle : H ≤ 4 * (S Y).natAbs
  · exact hle
  have hs := h.slope
  rw [hl] at hs
  have habs := Int.natAbs_eq (S Y)
  have hs' : -(H:Int) < 4*S Y ∧ 4*S Y < H := by omega
  have hx : H < 2*Y 0 := by
    by_cases he : H < 2*Y 0
    · exact he
    have hm := sq_mono (show 2*Y 0 ≤ H by omega)
    rw [two_sq] at hm
    have := large_sq hh
    unfold T at hs
    omega
  have he : Y 1 = Y 0 := by
    unfold S T at hs'
    by_cases hlt : Y 1 < Y 0
    · have := square_gap hlt
      omega
    by_cases hgt : Y 0 < Y 1
    · have := square_gap hgt
      omega
    omega
  have h₂ := h.1
  rw [he] at h₂
  have hg : Y 0 < Y 2 := by
    by_cases h' : Y 0 < Y 2
    · exact h'
    have := sq_mono (show Y 2 ≤ Y 0 by omega)
    omega
  have := square_gap hg
  omega

/-- The oriented input to the arithmetic part of §5. All bounds concern
the same window and the same height; the exceptional equality T = 4
is excluded only when invoking the lower bound on T. -/
structure RootBounds (Y : Roots) (H : Nat) : Prop where
  diff : SecondDiff Y
  large : 100 ≤ H
  upper : ∀ i, Y i ≤ H
  last : Y 4 = H
  formula : ∀ i : Fin 5, (Y i : Int)^2 = T Y + (i.val : Int)*S Y + (i.val : Int)^2
  first_pos : 0 < Y 0
  root_lower : ∀ i : Fin 5, 0 < i → H ≤ 3*Y i
  slope : 4*S Y = (H:Int)^2 - T Y - 16
  S_upper : 4*(S Y).natAbs ≤ H^2 + 16
  S_lower : H ≤ 4*(S Y).natAbs
  T_lower : T Y ≠ 4 → (H:Int) ≤ 4*T Y

theorem SecondDiff.bounds (h : SecondDiff Y) (hle : ∀ i, Y i ≤ H) (hl : Y 4 = H)
    (hh : 100 ≤ H) : RootBounds Y H where
  diff := h
  large := hh
  upper := hle
  last := hl
  formula := h.formula
  first_pos := h.first_pos hl hh
  root_lower := h.root_lower hl hh
  slope := by rw [← hl]; exact h.slope
  S_upper := h.S_upper hl (hle 0)
  S_lower := h.S_lower hl hh
  T_lower := h.T_lower hl hh

theorem RootBounds.pos (h : RootBounds Y H) (i : Fin 5) : 0 < Y i := by
  by_cases hz : i = 0
  · rw [hz]; exact h.first_pos
  have hl := h.root_lower i (by omega)
  have := h.large
  omega

theorem RootBounds.T_pos (h : RootBounds Y H) : 0 < T Y := by
  have h₀ := sq_mono (show 1 ≤ Y 0 from h.first_pos)
  exact Int.lt_of_lt_of_le (by decide) h₀

theorem RootBounds.S_ne (h : RootBounds Y H) : S Y ≠ 0 := by
  intro hz
  have hs := h.S_lower
  have := h.large
  rw [hz] at hs
  omega

/-- Orient any window of height at least 100. Reversal is the only
possible change to the given nonnegative roots. -/
theorem root_window (Y : Roots) (H : Nat) (h : SecondDiff Y)
    (hle : ∀ i, Y i ≤ H) (hm : ∃ i, Y i = H) (hh : 100 ≤ H) :
    ∃ Z : Roots, (Z = Y ∨ Z = fun i => Y i.rev) ∧ RootBounds Z H := by
  obtain ⟨Z,hz,hd,hu,hl⟩ := h.orient hle hm
  exact ⟨Z,hz,hd.bounds hu hl hh⟩

#print axioms root_window

end Buchi.S5
