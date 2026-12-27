/- The numerical obligations in §8, independent of Mathlib and the AAC tree. -/
namespace BuchiS8

def A : Nat := 2^200
def R : Nat := 2^2048
def gamma : Nat := 4 * A
def delta₀ : Nat := A / 2^40
def delta₁ : Nat := A / 2^15
def e₀ : Nat := 2^43
def e₁ : Nat := 2^18
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def sizes (delta e : Nat) : Prop :=
  0 < delta ∧ delta ≤ gamma ∧ gamma + 1 ≤ e * delta

theorem twoRegimes : sizes delta₀ e₀ ∧ sizes delta₁ e₁ := by
  unfold sizes
  decide +kernel

theorem removalCost (d p : Nat) (hd : d < 42) (hp : R < p) :
    fact d * e₀^(d+1) ≤ p := by
  have bound : ∀ i : Fin 42, fact i.val * e₀^(i.val+1) < R := by
    decide +kernel
  exact Nat.le_of_lt (Nat.lt_trans (bound ⟨d, hd⟩) hp)

def cost := 2 * 42 * delta₀ + delta₁
def kappa := (3 * 22 + 2) * gamma * fact 42 * e₁^42

theorem finalBound : kappa + cost + 2 < R / 2 := by decide +kernel

end BuchiS8
