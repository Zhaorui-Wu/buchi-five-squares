import Mathlib
namespace Buchi.S2

def num (A B c e : ℤ) := (A^2 - c*e*B^2)^2
def den (A B c e : ℤ) := 4*A*B*(A+c*B)*(A+e*B)
def bound (c e : ℤ) := 4*(c*e)^2*(e-c)^2

theorem dupBezout (A B c e : ℤ) :
    bound c e * B^7 =
    B*(-12*A^2 - 8*(c+e)*A*B + 4*(e-c)^2*B^2) * num A B c e +
    (3*A^3 - (c+e)*A^2*B - 5*c*e*A*B^2 + 2*c*e*(c+e)*B^3) * den A B c e := by
  unfold num den bound
  ring

theorem commonDivisor (A B c e g : ℤ) (hab : IsCoprime A B)
    (hf : g ∣ num A B c e) (hg : g ∣ den A B c e) : g ∣ bound c e := by
  have h : IsCoprime (A^2 - c*e*B^2) B := by
    rw [show A^2 - c*e*B^2 = A^2 + (-c*e*B)*B by ring]
    exact hab.pow_left.add_mul_right_left _
  have hc : IsCoprime g (B^7) := (IsCoprime.of_isCoprime_of_dvd_left (show IsCoprime (num A B c e) B from h.pow_left) hf).pow_right
  apply hc.dvd_of_dvd_mul_right
  rw [dupBezout]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

#print axioms commonDivisor
end Buchi.S2
