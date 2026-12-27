import ContactCut
import LatticeArrays

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing.Buchi06

namespace Buchi.S6
noncomputable section

/-- The exact ceiling of 10.83 A p^21 / 27 in raw degree units. -/
def lowOrder (p : ℕ) : ℕ := (1083*BuchiS8.A*p^21 + 2699)/2700

/-- The exact ceiling of 0.801880 A p^21. -/
def squareOrder (p : ℕ) : ℕ := (801880*BuchiS8.A*p^21 + 999999)/1000000

/-- The first coordinate of the first Witt vector (G₀ in the square chart). -/
def baseG : XY := ⟨(0,0), show 0 < 22 by decide⟩

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def planeWitt : Fin 2 → WittVector p (MvPolynomial XY k) :=
  aevalIdentity p (depInProof 2 22) k

/-- The inverse change of chart: S is V, T is U - iV - i². -/
def markSubst (i : Fin 5) (U : WittVector p (MvPolynomial XY k)) :
    MvPolynomial XY k →ₐ[k] MvPolynomial XY k :=
  let V := planeWitt k p 1
  let a : WittVector p (MvPolynomial XY k) := i.val
  ev k (depInProof 2 22) ![U - a * V - a^2, V]

def lowChange (i : Fin 5) : MvPolynomial XY k →ₐ[k] MvPolynomial XY k :=
  markSubst k p i (planeWitt k p 0)

def squareChange (i : Fin 5) : MvPolynomial XY k →ₐ[k] MvPolynomial XY k :=
  markSubst k p i (planeWitt k p 0 ^ 2)

def lowTest (i : Fin 5) : MvPolynomial XY k →ₗ[k] MvPolynomial XY k :=
  (keepBelow k (Finsupp.weight (Lattice.xWeight p)) (lowOrder p)).comp
    (lowChange k p i).toLinearMap

def squareTest (i : Fin 5) : MvPolynomial XY k →ₗ[k] MvPolynomial XY k :=
  (keepBelow k (fun a => a baseG) (squareOrder p)).comp
    (squareChange k p i).toLinearMap

theorem lowTest_zero (i : Fin 5) (f : MvPolynomial XY k) :
    lowTest k p i f = 0 ↔ ∀ a ∈ (lowChange k p i f).support,
      lowOrder p ≤ Finsupp.weight (Lattice.xWeight p) a :=
  keepBelow_zero _ _ _

theorem squareTest_zero (i : Fin 5) (f : MvPolynomial XY k) :
    squareTest k p i f = 0 ↔ X baseG ^ squareOrder p ∣ squareChange k p i f :=
  keepBelow_base _ _ _

theorem lowChange_zero : lowChange k p 0 = AlgHom.id k (MvPolynomial XY k) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i,j⟩,hj⟩
  erw [lowChange, markSubst, ev, aeval_X, AlgHom.id_apply]
  fin_cases i <;> simp [planeWitt, aevalIdentity, hj]

end
end Buchi.S6
