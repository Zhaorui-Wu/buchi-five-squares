import Mathlib

/-! §3. Explicit covariants and elimination for the binary cubic.
The two Bézout combinations already have a single discriminant as
multiplier, so a determinant estimate for Sylvester minors is unnecessary. -/

namespace Buchi.S3.Cubic

def J (A B C E r s : ℤ) : ℤ :=
  A*r^3 + B*r^2*s + C*r*s^2 + E*s^3

def disc (A B C E : ℤ) : ℤ :=
  B^2*C^2 - 4*A*C^3 - 4*B^3*E - 27*A^2*E^2 + 18*A*B*C*E

def Q (A B C E r s : ℤ) : ℤ :=
  (B^2 - 3*A*C)*r^2 + (B*C - 9*A*E)*r*s + (C^2 - 3*B*E)*s^2

def G (A B C E r s : ℤ) : ℤ :=
  (3*A*r^2 + 2*B*r*s + C*s^2) * ((B*C - 9*A*E)*r + 2*(C^2 - 3*B*E)*s) -
  (B*r^2 + 2*C*r*s + 3*E*s^2) * (2*(B^2 - 3*A*C)*r + (B*C - 9*A*E)*s)

set_option maxHeartbeats 1200000 in
theorem covariant (A B C E r s : ℤ) :
    4 * Q A B C E r s ^ 3 =
      G A B C E r s ^ 2 + 27 * disc A B C E * J A B C E r s ^ 2 := by
  unfold J Q G disc
  ring

theorem mordell (A B C E r s : ℤ) :
    (4 * Q A B C E r s)^3 - (4 * G A B C E r s)^2 =
      432 * disc A B C E * J A B C E r s ^ 2 := by
  linear_combination 16 * covariant A B C E r s

def lin (A B C E r s : ℤ) : ℤ :=
  (6*B*C*E - 27*A*E^2 - C^3)*r + 3*E*(C^2 - 3*B*E)*s

def quad (B C E r s : ℤ) : ℤ :=
  (C^2 - 4*B*E)*r^2 - 2*C*E*r*s - 3*E^2*s^2

theorem bezout (A B C E r s : ℤ) :
    disc A B C E * r^4 =
      lin A B C E r s * J A B C E r s + quad B C E r s * Q A B C E r s := by
  unfold disc lin J quad Q
  ring

theorem bezout_swap (A B C E r s : ℤ) :
    disc A B C E * s^4 =
      lin E C B A s r * J A B C E r s + quad C B A s r * Q A B C E r s := by
  rw [show disc A B C E = disc E C B A by unfold disc; ring,
      show J A B C E r s = J E C B A s r by unfold J; ring,
      show Q A B C E r s = Q E C B A s r by unfold Q; ring]
  exact bezout E C B A s r

#print axioms mordell
#print axioms bezout_swap
end Buchi.S3.Cubic
