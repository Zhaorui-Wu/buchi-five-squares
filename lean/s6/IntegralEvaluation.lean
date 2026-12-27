import IntegralStrips
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! §6: evaluation of the signed finite sum of the real strip integrals. -/
noncomputable section
namespace Buchi.S6.Strips

def baseIntegral (i j : ℕ) (swap : Bool) : ℝ :=
  let tri := stripIntegral i j 0 C 0 C 0
  let lo := if swap then stripIntegral i j 0 L 0 C (C-L)
            else stripIntegral i j 0 (C-L) L C L
  let sq := stripIntegral i j 0 L 0 L L
  let rect := if swap then stripIntegral i j 0 L 0 z z
              else stripIntegral i j 0 z 0 L L
  let d1 := if swap then lo else tri - lo
  tri - 5 * d1 + 10 * sq - 3 * rect

def contactIntegral (i j : ℕ) : ℝ :=
  (10 * stripIntegral i j b (C-L) e mid e +
    ∑ k ∈ Finset.range 5,
      (((k : ℝ) - 6) * stripIntegral i j (w k) L e e (top k) +
       (2 - (k : ℝ)) * stripIntegral i j L b e (top k) mid)) / 4

def termIntegral (i j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then baseIntegral 0 0 false else baseIntegral j 0 true)
  else baseIntegral i j false + contactIntegral i j

def coeff (n k : ℕ) : ℝ := (-1 : ℝ)^k * n.choose k

def gapIntegral : ℝ :=
  ∑ i ∈ Finset.range 22, coeff 21 i * ∑ j ∈ Finset.range 22, coeff 21 j * termIntegral i j

abbrev Good (d f a u v : ℕ) (m : ℤ) : Prop :=
  d < f ∧ a ≤ u ∧ a ≤ v ∧ m.natAbs ≤ 6 ∧ (v : ℤ)-u = ((f : ℤ)-d)*m

theorem eval_strip {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ 21) (hj : j ≤ 21)
    (d f a u v : ℕ) (m : ℤ) (hg : Good d f a u v m) :
    (strip i j d f a u v : ℝ) = (den : ℝ) / 4 * stripIntegral i j d f a u v :=
  strip_integral hi0 hi hj hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2

theorem eval_base {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ 21) (hj : j ≤ 21) (swap : Bool) :
    (base i j swap : ℝ) = den * baseIntegral i j swap := by
  have hs := eval_strip hi0 hi hj
  have hT := hs 0 C 0 C 0 (-1) (by decide +kernel)
  have hL := hs 0 (C-L) L C L (-1) (by decide +kernel)
  have hL' := hs 0 L 0 C (C-L) (-1) (by decide +kernel)
  have hS := hs 0 L 0 L L 0 (by decide +kernel)
  have hR := hs 0 z 0 L L 0 (by decide +kernel)
  have hR' := hs 0 L 0 z z 0 (by decide +kernel)
  cases swap <;>
    simp only [base, baseIntegral, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_sub,
      Int.cast_add, Int.cast_natCast, Int.cast_ofNat, hT, hL, hL', hS, hR, hR'] <;>
    generalize (den : ℝ) = D <;> ring

theorem sum_cast (n : ℕ) (g : ℕ → ℤ) :
    (sum n g : ℝ) = ∑ k ∈ Finset.range n, (g k : ℝ) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, Int.cast_add, ih, Finset.sum_range_succ]

theorem contact_geometry : ∀ k : Fin 5,
    Good (w k) L e e (top k) (6-(k : ℤ)) ∧
    Good L b e (top k) mid ((k : ℤ)-2) := by
  decide +kernel

theorem eval_contact {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ 21) (hj : j ≤ 21) :
    (contact i j : ℝ) = den * contactIntegral i j := by
  have hs := eval_strip hi0 hi hj
  have hE := hs b (C-L) e mid e (-2) (by decide +kernel)
  simp only [contact, contactIntegral, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast, hE, sum_cast]
  rw [← mul_div_assoc, mul_comm (den : ℝ), mul_div_assoc, mul_comm _ ((den : ℝ)/4),
    mul_add, Finset.mul_sum]
  congr 1
  · generalize (den : ℝ) = D
    ring
  · apply Finset.sum_congr rfl
    intro k hk
    have hg := contact_geometry ⟨k, Finset.mem_range.mp hk⟩
    simp only [Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
      hs _ _ _ _ _ _ hg.1, hs _ _ _ _ _ _ hg.2]
    generalize (den : ℝ) = D
    ring

theorem eval_coeff {n k : ℕ} (hk : k ≤ n) : (weight n k : ℝ) = coeff n k := by
  have hf (t : ℕ) : fact t = Nat.factorial t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [fact, Nat.factorial_succ, ih]
  have hc : choose n k = n.choose k := by
    rw [choose, hf, hf, hf, Nat.choose_eq_factorial_div_factorial hk]
  unfold weight coeff
  by_cases he : Even k
  · simp [hc, he.neg_one_pow, Nat.even_iff.mp he]
  · simp [hc, (Nat.not_even_iff_odd.mp he).neg_one_pow, mt Nat.even_iff.mpr he]

theorem strip_zero (f a u v : ℕ) (hf : 0 < f) :
    stripIntegral 0 0 0 f a u v = f * ((u : ℝ) + v - 2 * a) / (2 * (U : ℝ)^2) := by
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  have ht (y : ℝ) :
      (∫ x in (a : ℝ)/U..along 0 f u v y/U, kernel 0 0 x y) =
        ((u : ℝ) - a) / U + (((v : ℝ)-u)/f) * y := by
    simp [kernel, along, intervalIntegral.integral_const]
    field_simp [U_pos.ne']
    ring
  unfold stripIntegral
  simp_rw [ht]
  rw [intervalIntegral.integral_add (g := fun y : ℝ => (((v : ℝ)-u)/f) * y)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, Nat.cast_zero, zero_div]
  field_simp [U_pos.ne']
  ring

theorem eval_zero : (zero : ℝ) = den * baseIntegral 0 0 false := by
  have hd0 : den / (2*U^2) * (2*U^2) = den := by decide +kernel
  have hd : ((den / (2*U^2) : ℕ) : ℝ) * (2*(U : ℝ)^2) = den := by exact_mod_cast hd0
  simp only [baseIntegral, Bool.false_eq_true, ↓reduceIte,
    strip_zero C 0 C 0 (by decide), strip_zero (C-L) L C L (by decide),
    strip_zero L 0 L L (by decide), strip_zero z 0 L L (by decide),
    zero, Int.cast_pow, Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_zero, Nat.cast_sub (show L ≤ C by decide)]
  rw [← hd]
  generalize ((den / (2*U^2) : ℕ) : ℝ) = D
  field_simp [U_pos.ne']
  ring

theorem eval_term {i j : ℕ} (hi : i ≤ 21) (hj : j ≤ 21) :
    (term i j : ℝ) = den * termIntegral i j := by
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j
      exact eval_zero
    · simpa only [term, termIntegral, BEq.rfl, beq_eq_false_iff_ne.mpr hj0, Bool.false_eq_true,
        hj0, ↓reduceIte] using eval_base (Nat.pos_of_ne_zero hj0) hj (Nat.zero_le 21) true
  · simp only [term, termIntegral, beq_eq_false_iff_ne.mpr hi0, Bool.false_eq_true, hi0,
      ↓reduceIte, Int.cast_add, eval_base (Nat.pos_of_ne_zero hi0) hi hj,
      eval_contact (Nat.pos_of_ne_zero hi0) hi hj, mul_add]

theorem eval_gap : (gap : ℝ) = den * gapIntegral := by
  unfold gap gapIntegral
  rw [sum_cast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Int.cast_mul, eval_coeff hi', sum_cast, mul_left_comm (den : ℝ)]
  apply congrArg (coeff 21 i * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Int.cast_mul, eval_coeff hj', eval_term hi' hj', mul_left_comm]

#print axioms eval_gap

theorem den_pos : 0 < (den : ℝ) := by exact_mod_cast (show 0 < den by decide +kernel)

theorem integral_mean : (2762969 : ℝ) / 10^9 ≤ gapIntegral := by
  have h : (2762969 : ℝ) * den ≤ (gap : ℝ) * 10^9 := by exact_mod_cast mean
  rw [eval_gap, mul_assoc, mul_comm (2762969 : ℝ)] at h
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 10^9)).mpr (le_of_mul_le_mul_left h den_pos)

theorem integral_remaining :
    (304220 : ℝ) / 10^9 < gapIntegral - (tNum : ℝ) / tDen - (eNum : ℝ) / eDen := by
  have ht : 0 < (tDen : ℝ) := by exact_mod_cast (show 0 < tDen by decide +kernel)
  have he : 0 < (eDen : ℝ) := by exact_mod_cast (show 0 < eDen by decide +kernel)
  have hm : (304220 : ℝ) * den * tDen * eDen <
      ((gap : ℝ) * tDen * eDen - tNum * (den : ℝ) * eDen - eNum * (den : ℝ) * tDen) *
        10^9 := by exact_mod_cast remaining
  rw [eval_gap] at hm
  have hd := den_pos
  generalize (den : ℝ) = D at hm hd
  generalize (tDen : ℝ) = T at hm ht ⊢
  generalize (eDen : ℝ) = E at hm he ⊢
  generalize (tNum : ℝ) = t at hm ⊢
  generalize (eNum : ℝ) = e' at hm ⊢
  field_simp
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hm]

#print axioms integral_mean
#print axioms integral_remaining

end Buchi.S6.Strips
