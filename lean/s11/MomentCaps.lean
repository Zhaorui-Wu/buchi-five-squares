import Mathlib
import Bounds

namespace Buchi.S11
noncomputable section
open BuchiS8

private theorem dyadic (n : ℕ) : ∃ u : ℕ, 0 < u ∧ u = 2^n :=
  ⟨_, Nat.pow_pos (by decide : 0 < 2), rfl⟩

/-- The reciprocal of c from §2. Keep this factor symbolic throughout:
    the exponent exceeds the kernel's limit for evaluating Nat.pow. -/
def invC : ℕ := (dyadic 426000050684).choose
def N₀ : ℕ := R^4 * invC
def divisorPower (n r : ℕ) : ℕ := n - 2 * r^2 + 1
def g₀ : ℕ := divisorPower N₀ R
def primeK : ℕ := R^100 * invC
def halfK : ℕ := primeK / 2

theorem invC_pos : 0 < invC := (dyadic 426000050684).choose_spec.1
theorem invC_eq : invC = 2^426000050684 := (dyadic 426000050684).choose_spec.2

/-- Clear the factor two and compare only the small coefficients. -/
private theorem lift_cap (a b : ℕ)
    (h : (a + b*R^4)*2 ≤ R^100) :
    a + b*N₀ ≤ halfK := by
  unfold halfK primeK N₀
  generalize hu : invC = u
  have hpos : 0 < u := hu ▸ invC_pos
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  refine le_trans ?_ (Nat.mul_le_mul_right u h)
  rw [Nat.mul_right_comm _ 2, Nat.add_mul a _ u, Nat.mul_assoc b]
  exact Nat.mul_le_mul_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right a hpos) _)

theorem moment_mult_lt : 5*R^2 + (2*R+1)*N₀ < halfK := by
  apply Nat.succ_le_iff.mp
  rw [Nat.succ_eq_add_one, Nat.add_right_comm]
  exact lift_cap (5*R^2+1) (2*R+1) (by decide +kernel)

private theorem r_le_n : R ≤ N₀ := by
  unfold N₀
  exact le_trans (by decide +kernel : R ≤ R^4) (Nat.le_mul_of_pos_right _ invC_pos)

private theorem g_le_aux (n r : ℕ) (h : r ≤ 2*r^2) :
    divisorPower n r ≤ n - r + 1 :=
  Nat.add_le_add_right (Nat.sub_le_sub_left h n) 1

private theorem g_le : g₀ ≤ N₀-R+1 :=
  g_le_aux N₀ R (by decide +kernel)

private theorem one_cap {a n k : ℕ} (h : a + 1*n ≤ k) : a+n ≤ k := by
  rwa [one_mul] at h

private theorem zero_cap {a n k : ℕ} (h : a + 0*n ≤ k) : a ≤ k := by
  rwa [zero_mul, add_zero] at h

private theorem total_le : R+N₀ ≤ halfK :=
  one_cap (lift_cap R 1 (by decide +kernel))

private theorem clear_le : R^27 + 2^50*A ≤ halfK :=
  zero_cap (lift_cap (R^27 + 2^50*A) 0 (by decide +kernel))

theorem moment_caps :
    R ≤ N₀ ∧ g₀ ≤ N₀-R+1 ∧ 5*R^2 + (2*R+1)*N₀ ≤ halfK ∧
    R+N₀ ≤ halfK ∧ R^27 + 2^50*A ≤ halfK :=
  ⟨r_le_n, g_le, moment_mult_lt.le, total_le, clear_le⟩

#print axioms moment_caps
end
end Buchi.S11
