import TailGrid

open Buchi.S6.Lattice Buchi.S6.Tail

namespace Buchi.S6.Mean

private theorem tolerance (p : ℕ) [hp : Fact p.Prime] :
    882 * (p:ℝ)^21 + 1 ≤ 1/10^48 * mesh p := by
  have h : (1:ℝ) ≤ (p:ℝ)^21 := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  unfold mesh BuchiS8.A
  push_cast
  linarith

/-- The grid size and every possible perturbed simplex size are within
the common relative tolerance used in the kernel comparison. -/
theorem scale (p : ℕ) [hp : Fact p.Prime] :
    10^50 ≤ size p ∧ 10^45 * (882*p^21) ≤ size p ∧
    ∀ n : ℕ, size p ≤ n → n ≤ size p + 882*p^21 →
      |(n:ℝ) - 43*mesh p| ≤ 1/10^48 * mesh p := by
  have h1 : 1 ≤ p^21 := Nat.one_le_pow _ p hp.out.one_le
  have h2 : 10^50 * p^21 ≤ size p := by
    unfold size
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (show 10^50 * 27 ≤ 43 * BuchiS8.A by decide +kernel)
  refine ⟨by omega, by omega, ?_⟩
  intro n hn hn'
  have hi : 27 * size p ≤ 43 * BuchiS8.A * p^21 := by unfold size; omega
  have lo : 43 * BuchiS8.A * p^21 ≤ 27 * size p + 27 := by unfold size; omega
  have hl : 43 * (BuchiS8.A:ℝ) * (p:ℝ)^21 ≤ 27 * (n:ℝ) + 27 := by
    exact_mod_cast (show 43 * BuchiS8.A * p^21 ≤ 27 * n + 27 by omega)
  have hu : 27 * (n:ℝ) ≤ 43 * (BuchiS8.A:ℝ) * (p:ℝ)^21 + 27 * (882 * (p:ℝ)^21) := by
    exact_mod_cast (show 27 * n ≤ 43 * BuchiS8.A * p^21 + 27 * (882 * p^21) by omega)
  have ht := tolerance p
  unfold mesh at ht ⊢
  rw [abs_le]
  constructor <;> linarith only [ht, hl, hu, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 21]

theorem scale_arg (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : 0 ≤ x)
    (c : ℕ) (hc : c ≤ 42*p^21) :
    |((⌊x * mesh p⌋₊ + c : ℕ) : ℝ) + 1 - x * mesh p| ≤ 1/10^48 * mesh p := by
  have h0 := mul_nonneg hx (mesh_pos p).le
  have hc' : (c:ℝ) ≤ 42 * (p:ℝ)^21 := by exact_mod_cast hc
  rw [Nat.cast_add, abs_le]
  constructor <;> linarith only [tolerance p, Nat.floor_le h0, Nat.lt_floor_add_one (x * mesh p),
    hc', Nat.cast_nonneg (α := ℝ) c, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 21]

#print axioms scale
#print axioms scale_arg
end Buchi.S6.Mean
