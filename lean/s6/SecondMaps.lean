import ContactPair
import LatticeSplit

open MvPolynomial
open Arithmetic.WittCoordinateVanishing.Buchi06
namespace Buchi.S6
noncomputable section
open Buchi.S6.Lattice

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
local notation "Poly" => MvPolynomial XY k
local notation "W" => WittVector p Poly

/-- Recover the original complementary coordinate from M_i = G², M_j = V.
    In the square rows V itself will be the square of an independent B. -/
def secondS (i j : Fin 5) (V : W) : W :=
  pairSlope k p i j * (V - planeWitt k p 0 ^ 2 - ((j.val : W)^2 - (i.val : W)^2))

def secondChange (i j : Fin 5) (V : W) : Poly →ₐ[k] Poly :=
  chartEval k p (planeWitt k p 0) (secondS k p i j V)

def secondLo (i : Fin 5) (j : {j : Fin 5 // j ≠ i}) : Poly →ₗ[k] Poly :=
  (keepBelow k (fun a => a baseG) (squareOrder p)).comp
    ((keepBelow k (Finsupp.weight (yWeight p)) (lowOrder p)).comp
      (secondChange k p i j.val (planeWitt k p 1)).toLinearMap)

def secondSq (i : Fin 5) (j : {j : Fin 5 // j < i}) : Poly →ₗ[k] Poly :=
  (keepBelow k (fun a => a baseG) (squareOrder p)).comp
    ((keepBelow k (fun a => a v0) (squareOrder p)).comp
      (secondChange k p i j.val (planeWitt k p 1 ^ 2)).toLinearMap)

theorem secondLo_coeff (i : Fin 5) (j : {j : Fin 5 // j ≠ i}) (f : Poly) (a : XY →₀ ℕ) :
    (secondLo k p i j f).coeff a =
      if a baseG < squareOrder p ∧ Finsupp.weight (yWeight p) a < lowOrder p
      then (secondChange k p i j.val (planeWitt k p 1) f).coeff a else 0 := by
  simp only [secondLo,LinearMap.comp_apply,AlgHom.toLinearMap_apply,keepBelow_coeff]
  split_ifs <;> grind

theorem secondSq_coeff (i : Fin 5) (j : {j : Fin 5 // j < i}) (f : Poly) (a : XY →₀ ℕ) :
    (secondSq k p i j f).coeff a =
      if a baseG < squareOrder p ∧ a v0 < squareOrder p
      then (secondChange k p i j.val (planeWitt k p 1 ^ 2) f).coeff a else 0 := by
  simp only [secondSq,LinearMap.comp_apply,AlgHom.toLinearMap_apply,keepBelow_coeff]
  split_ifs <;> grind

#print axioms secondLo_coeff
#print axioms secondSq_coeff
end
end Buchi.S6
