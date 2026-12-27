import TriWeight
import FlowRees

open Polynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section

def triScale (k : Type) [Field k] (p : ℕ) :
    MvPolynomial XY k →+* (MvPolynomial XY k)[X] := S9.slotScale C (triWeight p)

/-- Positive slots preserve their principal monomial up to a scalar
and a base-slot shift; the latter may be nonzero after squaring. -/
def TriGood {k : Type} [Field k] (p : ℕ)
    (E : MvPolynomial XY k →ₐ[k] MvPolynomial XY k) (h : XY → ℕ) : Prop :=
  ∀ v : XY, v ≠ Lattice.v0 →
    (triScale k p (E (MvPolynomial.X v))).natDegree ≤ triWeight p v ∧
    ∃ c : k, c ≠ 0 ∧ (triScale k p (E (MvPolynomial.X v))).coeff (triWeight p v) =
      MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single Lattice.v0 (h v)) c

variable (k : Type) [Field k] (p : ℕ)
local notation "R" => MvPolynomial XY k
local notation "W" => WittVector p R
local notation "δ" => triScale k p

theorem triScale_X (v : XY) : δ (MvPolynomial.X v) =
    X ^ triWeight p v * C (MvPolynomial.X v) := by
  simp [triScale,S9.slotScale]

theorem triScale_C (c : k) : δ (MvPolynomial.C c) = C (MvPolynomial.C c) := by
  simp [triScale,S9.slotScale]


end
end Buchi.S6
