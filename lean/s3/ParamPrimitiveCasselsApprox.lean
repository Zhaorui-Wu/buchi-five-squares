import Mathlib

/-! Simultaneous integral approximation in three coordinates. The bin
index is the quotient modulo N, avoiding divisions in the final bounds. -/

namespace Buchi.S3.Param
namespace SmallZero

abbrev Vec := Fin 3 → ℤ
abbrev Mat := Fin 3 → Fin 3 → ℤ

theorem approx (x : Vec) {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m) :
    ∃ (k : ℤ) (y : Vec), k ≠ 0 ∧ |k| ≤ (N:ℤ)^3 ∧
      ∀ i, N * |m*y i - k*x i| < m := by
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  let a (j : Fin (N^3+1)) (i : Fin 3) := (N:ℤ)*j.val*x i
  let f (j : Fin (N^3+1)) (i : Fin 3) : Fin N :=
    ⟨((a j i / m) % N).toNat, by
      have := Int.emod_lt_of_pos (a j i / m) hn
      omega⟩
  obtain ⟨r,s,hrs,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hd (i : Fin 3) : (N:ℤ) ∣ a s i / m - a r i / m := by
    apply Int.modEq_iff_dvd.mp
    have h := congrArg Fin.val (congrFun hf i)
    change ((a r i / m) % N).toNat = ((a s i / m) % N).toNat at h
    have h₁ := Int.emod_nonneg (a r i / m) hn.ne'
    have h₂ := Int.emod_nonneg (a s i / m) hn.ne'
    change (a r i / m) % N = (a s i / m) % N
    omega
  choose y hy using hd
  refine ⟨(s.val:ℤ)-r.val,y,?_,?_,?_⟩
  · intro he
    exact hrs (Fin.ext (by omega))
  · have hs : (s.val:ℤ) ≤ (N:ℤ)^3 := by exact_mod_cast Nat.le_of_lt_succ s.isLt
    have hr : (r.val:ℤ) ≤ (N:ℤ)^3 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    rw [abs_le]
    omega
  intro i
  have h : N * (m*y i - ((s.val:ℤ)-r.val)*x i) = a r i % m - a s i % m := by
    rw [Int.emod_def (a r i), Int.emod_def (a s i)]
    calc
      _ = m * ((N:ℤ)*y i) - (a s i - a r i) := by unfold a; ring
      _ = _ := by rw [← hy]; ring
  rw [← abs_of_pos hn, ← abs_mul, h]
  have := Int.emod_nonneg (a r i) hm.ne'
  have := Int.emod_nonneg (a s i) hm.ne'
  have := Int.emod_lt_of_pos (a r i) hm
  have := Int.emod_lt_of_pos (a s i) hm
  rw [abs_lt]
  omega

theorem smaller {x : Vec} {m N : ℤ} (hm : 0 < m)
    (hx : ∀ i, |x i| ≤ m) (hmax : ∃ i, |x i| = m)
    (hn : 0 < N) {k : ℤ} {y : Vec} (hk : k ≠ 0) (hsmall : |k| < m)
    (he : ∀ i, N * |m*y i - k*x i| < m) : y ≠ 0 ∧ ∀ i, |y i| < m := by
  have h (i) : |m*y i - k*x i| < m :=
    (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ N by omega)).trans_lt (he i)
  constructor
  · rintro rfl
    obtain ⟨i,hi⟩ := hmax
    have he := h i
    rw [Pi.zero_apply,mul_zero,zero_sub,abs_neg,abs_mul,hi] at he
    exact (not_le.mpr he) (le_mul_of_one_le_left hm.le
      (show 1 ≤ |k| from Int.add_one_le_of_lt (abs_pos.mpr hk)))
  intro i
  apply lt_of_mul_lt_mul_left _ hm.le
  calc
    _ = |m*y i| := by rw [abs_mul,abs_of_pos hm]
    _ = |(m*y i-k*x i) + k*x i| := by rw [sub_add_cancel]
    _ ≤ |m*y i-k*x i| + |k*x i| := abs_add_le _ _
    _ < m + |k| * m := by
      rw [abs_mul k]
      exact add_lt_add_of_lt_of_le (h i) (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show |k|+1 ≤ m by omega) hm.le]

end SmallZero
end Buchi.S3.Param
