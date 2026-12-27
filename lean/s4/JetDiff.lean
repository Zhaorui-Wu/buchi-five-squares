import Mathlib

/- Derivative numerators on a plane curve. No division in the ring of
   formal power series, even over a branch point of the projection. -/
open Polynomial
namespace Buchi.S4.Window.NF.RR.JD
noncomputable section
variable {K : Type} [Field K]

def dx (F : K[X][X]) : K[X][X] :=
  PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs F)

@[simp] theorem coeff_dx (F : K[X][X]) (i : ℕ) :
    (dx F).coeff i = (F.coeff i).derivative := rfl

def flow (F G : K[X][X]) := F.derivative * dx G - dx F * G.derivative

def U (F : K[X][X]) : ℕ → K[X][X]
  | 0 => X
  | k+1 => F.derivative * flow F (U F k) - ((2*k : ℕ) : K[X][X]) * U F k * flow F F.derivative

def V (F : K[X][X]) (k : ℕ) := (k.factorial : K[X][X]) * F.derivative ^ (2*k)

end
end Buchi.S4.Window.NF.RR.JD
