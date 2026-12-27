/- Section 10's exact integer specialization, no Mathlib or oracle. -/
namespace Buchi.S10
def A : Nat := 2^200
def a : Nat := 5 * 1880 * A / (6 * 10^6) - 100
def s : Nat := 3 * (a - A / 2^32 - 100) - 3 * 42 * (A / 2^40)
def den : Nat := 1000 * 27
def num : Nat := (2 * den + 30 * 824 * 43) * A
def d : Nat := (num + den - 1) / den
def weights : Nat → Nat
 | 0 => 1
 | i+1 => (1+30*(i+1)) * weights i

theorem check :
    0 < s ∧ (d-1)*den < num ∧ num ≤ d*den ∧ (1+30*21)*s ≤ d ∧
    3 * d^22 / (s^22 * weights 21) = 3002700430423764826139892154305384059 := by
  decide +kernel
#print axioms check
end Buchi.S10
