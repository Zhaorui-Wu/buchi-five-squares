import ProjectChoiceRoots

/-! §2: integral sign product. Variables (Y₀, Y₁, Z). -/
namespace Buchi.S2.Radical
noncomputable section
open MvPolynomial

abbrev R3 := MvPolynomial (Fin 3) ℤ

def f (i : ℕ) : R3 :=
  C (1-(i:ℤ)) * X 0 ^ 2 + C (i:ℤ) * X 1 ^ 2 + C ((i:ℤ) * (i-1:ℤ))

def q (t i : ℕ) : R3 := C (((t:ℤ)^i)^2) * f i
def base (t : ℕ) : R3 := (X 2 - X 0 - C (t:ℤ) * X 1)^2

def eliminate {R : Type*} [CommRing R] (a b c d : R) : R :=
  ((a+b-(c+d))^2 - 4*(a*b+c*d))^2 - 64*(a*b)*(c*d)

def V (t : ℕ) : R3 := eliminate (base t) (q t 2) (q t 3) (q t 4)

variable {R : Type*} [CommRing R]

theorem eliminate_map {S : Type*} [CommRing S] (e : R →+* S) (a b c d : R) :
    e (eliminate a b c d) = eliminate (e a) (e b) (e c) (e d) := by
  simp [eliminate, map_ofNat]

theorem sign_product (x y u v : R) :
    eliminate (x^2) (y^2) (u^2) (v^2) =
      ((x-y-(u+v))*(x-y+(u+v)) * ((x+y-(u-v))*(x+y+(u-v)))) *
      ((x-y-(u-v))*(x-y+(u-v)) * ((x+y-(u+v))*(x+y+(u+v)))) := by
  rw [show (x-y-(u+v))*(x-y+(u+v)) * ((x+y-(u-v))*(x+y+(u-v))) =
        (x^2+y^2-(u^2+v^2))^2 - 4*(x^2*y^2+u^2*v^2) - 8*x*y*u*v by ring,
      show (x-y-(u-v))*(x-y+(u-v)) * ((x+y-(u+v))*(x+y+(u+v))) =
      (x^2+y^2-(u^2+v^2))^2 - 4*(x^2*y^2+u^2*v^2) + 8*x*y*u*v by ring]
  unfold eliminate
  conv_rhs => rw [mul_comm, ← sq_sub_sq]
  congr 1
  ring
end
end Buchi.S2.Radical
