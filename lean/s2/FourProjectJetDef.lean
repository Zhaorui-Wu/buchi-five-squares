import FourLocalCubic
import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries
namespace Buchi.S2.FourBranch
noncomputable section
variable {K : Type} [Field K]

def dz (A B x y z : K) := A*y*(2*z-y) + B*x*(x-2*z)

def Smooth (A B C x y z : K) : Prop :=
  dz B C y z x ≠ 0 ∨ dz C A z x y ≠ 0 ∨ dz A B x y z ≠ 0

def NonRadial (x y z : PowerSeries K) : Prop :=
  x.constantCoeff * coeff 1 y ≠ y.constantCoeff * coeff 1 x ∨
  y.constantCoeff * coeff 1 z ≠ z.constantCoeff * coeff 1 y ∨
  z.constantCoeff * coeff 1 x ≠ x.constantCoeff * coeff 1 z

end
end Buchi.S2.FourBranch
